"""Captures des webcams Viewsurf de WEBCAMS (ffmpeg + Python pur).

  python capture.py --verifier              -> capturer=true/false (jour, marée, houle)
  python capture.py                         -> capture les webcams dont les conditions sont remplies
  python capture.py --force                 -> capture quoi qu'il arrive, sans filtre (test)
  python capture.py --timelapse IMAGES      -> timelapse des images d'une journée (une par webcam)
  python capture.py --reperes VIDEO ID T,.. -> vues serrées de référence d'une caméra mobile (reperes.json)
  options : --sortie DOSSIER (défaut : sortie), --webcam ID (une seule webcam)

Lancé par GitHub Actions (.github/workflows/capture.yml et timelapse.yml), ou à la main ; un seul
lancement traite toutes les webcams (quota de minutes). Conditions, par webcam : il fait jour
(lever - 30 min à coucher + 30 min), la hauteur d'eau SHOM au port de référence atteint
hauteur_min et, si houle_min est défini, la hauteur des vagues Open-Meteo l'atteint aussi (si le
SHOM ou Open-Meteo ne répond pas, on capture quand même).

La playlist HLS garde les ~144 dernières secondes du direct : on télécharge les derniers segments
(12 s chacun) au lieu d'attendre, on les assemble en une vidéo d'une minute (sans réencodage) et
ffmpeg en extrait NB_IMAGES images espacées de ECART secondes. Une capture inutile (image noire ou
figée) est jetée.

La caméra de La Tranche filme par clips d'environ 2 min 24 s, parfois espacés : on prend le clip en cours ou le
dernier terminé de moins de 30 min ; un clip déjà dans la release du jour n'est pas renvoyé. S'il n'y
a pas de clip récent alors que la marée est bonne, on envoie le dernier clip encore en ligne, sinon la
dernière image fixe de Viewsurf, avec une alerte (une seule fois par clip ou image, même sur
plusieurs jours : le workflow garde la trace des secours envoyés dans des tags envoye-NOM).

La caméra de la Coubre (tour=True) tourne en direct continu sur plusieurs vues (~12 min) : on prend
les ~144 s disponibles, la vidéo seulement autour d'une vue serrée des rouleaux et les images seulement
face à la mer ; si aucune des deux n'est reconnue, tout le direct disponible part tel quel (capture
brute), une fois par heure au plus, sinon rien (le lancement suivant tombera ailleurs dans le tour).

Sortie : DOSSIER/ID_AAAA-MM-JJ_HHhMM.mp4 et ID_AAAA-MM-JJ_HHhMM_1..5.jpg (heure de prise de vue,
lue sur l'image quand la caméra l'incruste), une ligne de journal par lancement dans DOSSIER/capture.log.
Si TELEGRAM_TOKEN et TELEGRAM_CHAT sont définis, l'album (date, marée, vagues, vent en légende)
est envoyé au bot Telegram (configuration : config_telegram.py) ; seule la première capture
d'une marée fait sonner le téléphone, les suivantes (et les tests --force) arrivent en silence.
"""
import base64, json, math, os, re, shutil, subprocess, sys, time, urllib.error, urllib.request
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path

WEBCAMS = [
    {"id": "la-tranche", "nom": "La Tranche-sur-Mer — embarcadère",
     "page": "https://pv.viewsurf.com/2094/La-Tranche-sur-mer-Embarcadere",
     "image_fixe": "https://filmspv.viewsurf.com/latranchesurmer02_live/media.jpg",
     "port": "AIGUILLON_SUR_MER", "hauteur_min": 4.00, "houle_min": 1.0,
     "lieu": (46.345, -1.433), "mer": (46.33, -1.45), "heure_incrustee": True, "cadrage": None,
     "tour": False},
    {"id": "coubre", "nom": "La Tremblade — phare de la Coubre",
     "page": "https://pv.viewsurf.com/1830/La-Tremblade-Phare-de-la-Coubre-Cote-Sauvage",
     "image_fixe": "https://filmspv.viewsurf.com/cotesauvage_live.stream/media.jpg",
     "port": "LA_PALMYRE", "hauteur_min": 3.40, "houle_min": None,
     "lieu": (45.695, -1.231), "mer": (45.68, -1.27), "heure_incrustee": False, "cadrage": None,
     "tour": True},
]
# hauteur_min : m au-dessus du zéro des cartes au port SHOM ; houle_min : m de vagues (Open-Meteo),
# None = pas de condition ; lieu : soleil et vent ; mer : vagues ; heure_incrustee : la caméra écrit
# l'heure de prise de vue sur l'image ; cadrage : (x, y, largeur, hauteur) en fractions de l'image,
# vidéo recadrée 1280 px pour le téléphone, None = vidéo entière ; tour : caméra mobile qui fait le
# tour de plusieurs vues en ~12 min (direct continu) : vidéo seulement sur les vues serrées des
# rouleaux, images seulement face à la mer (voir capture_tour)
FLUX = "https://{hote}.quanteec.com/contents/encodings/live/{source}/master.m3u8"
HOTES = ["ds2-cache", "ds1-cache"]   # le lecteur du site passe de l'un à l'autre
SHOM = "https://services.data.shom.fr/b2q8lrcdl4s04cbabsj4nhcb/hdm/spm/"
MAREE = SHOM + "wl?harborName={port}&duration=1&date={jour}&utc=standard&nbWaterLevels=288"
COEFF = SHOM + "coeff?harborName={port}&duration=1&date={jour}&utc=1&correlation=1"
VAGUES = ("https://marine-api.open-meteo.com/v1/marine?latitude={0}&longitude={1}"
          "&current=wave_height,wave_direction,wave_period,swell_wave_height,swell_wave_period")
VENT = ("https://api.open-meteo.com/v1/forecast?latitude={0}&longitude={1}"
        "&current=wind_speed_10m,wind_direction_10m,wind_gusts_10m")
DUREE_VIDEO = 60                    # s
NB_IMAGES, ECART = 5, 10            # 5 images espacées de 10 s
INTERVALLE = timedelta(minutes=15)  # écart entre deux lancements (première capture d'une marée)
FRAICHEUR = timedelta(minutes=30)   # âge maximal du dernier clip terminé de la caméra
MARGE = timedelta(minutes=30)
# caméra mobile (tour) : vues serrées des rouleaux reconnues par corrélation avec les vues de
# référence de reperes.json (vignettes en gris, bas de l'image), vue face à la mer par les couleurs
REPERES = Path(__file__).parent / "reperes.json"
VIGNETTE, HAUT = (96, 54), 0.4       # gris ; on ignore les 40 % du haut (ciel, nuages)
SERRE_SEUIL, SERRE_DUREE = 0.85, 8   # corrélation minimale, durée minimale (s)
COULEUR, MER_DUREE = (64, 36), 5     # vignettes couleur ; durée minimale face à la mer (s)
BRUT = timedelta(minutes=60)         # aucune vue reconnue : capture brute, une par heure au plus
NON_RECONNUE = set()                 # id des caméras dont la capture de ce lancement est brute
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)", "Referer": "https://maree.shom.fr/"}
JOURS = ["lundi", "mardi", "mercredi", "jeudi", "vendredi", "samedi", "dimanche"]
ROSE = ["N", "NNE", "NE", "ENE", "E", "ESE", "SE", "SSE", "S", "SSO", "SO", "OSO", "O", "ONO", "NO", "NNO"]
BEAUFORT = [1, 6, 12, 20, 29, 39, 50, 62, 75, 89, 103, 118]    # km/h, seuils des forces 1 à 12
try:
    from zoneinfo import ZoneInfo
    PARIS = ZoneInfo("Europe/Paris")
except Exception:                   # Windows sans tzdata : heure locale du PC
    PARIS = None


def _get(url, binaire=False):
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=30) as r:
        data = r.read()
    return data if binaire else data.decode("utf-8", "replace")


def _ffmpeg():
    return shutil.which("ffmpeg") or str(next(
        Path.home().glob("AppData/Local/Microsoft/WinGet/Packages/Gyan.FFmpeg*/*/bin/ffmpeg.exe")))


def _num(x, decimales=1):
    return f"{x:.{decimales}f}".replace(".", ",")


def soleil(jour, lieu):
    """(lever, coucher) en UTC au lieu (lat, lon), formule NOAA simplifiée (précision ~2 min)."""
    LAT, LON = lieu
    n = jour.timetuple().tm_yday
    g = 2 * math.pi / 365 * (n - 1)
    eqt = 229.18 * (0.000075 + 0.001868 * math.cos(g) - 0.032077 * math.sin(g)
                    - 0.014615 * math.cos(2 * g) - 0.040849 * math.sin(2 * g))
    decl = (0.006918 - 0.399912 * math.cos(g) + 0.070257 * math.sin(g) - 0.006758 * math.cos(2 * g)
            + 0.000907 * math.sin(2 * g) - 0.002697 * math.cos(3 * g) + 0.00148 * math.sin(3 * g))
    lat = math.radians(LAT)
    ha = math.degrees(math.acos(math.cos(math.radians(90.833)) / (math.cos(lat) * math.cos(decl))
                                - math.tan(lat) * math.tan(decl)))
    minuit = datetime(jour.year, jour.month, jour.day, tzinfo=timezone.utc)
    midi = 720 - 4 * LON - eqt
    return minuit + timedelta(minutes=midi - 4 * ha), minuit + timedelta(minutes=midi + 4 * ha)


_series = {}


def maree(cam, local):
    """Marée prédite à l'heure légale `local` : hauteur interpolée entre deux points SHOM (5 min),
    sens, pleine mer la plus proche (heure, hauteur) et son coefficient (None si indisponible)."""
    jour, port = f"{local:%Y-%m-%d}", cam["port"]
    if (port, jour) not in _series:
        points = json.loads(_get(MAREE.format(port=port, jour=jour)))[jour]
        _series[port, jour] = [(int(h[:2]) * 60 + int(h[3:5]), v) for h, v in points]
    serie = _series[port, jour]
    minutes = local.hour * 60 + local.minute + local.second / 60
    hauteur, montante = serie[-1][1], False
    for (m1, v1), (m2, v2) in zip(serie, serie[1:]):
        if m1 <= minutes <= m2:
            hauteur, montante = v1 + (v2 - v1) * (minutes - m1) / (m2 - m1), v2 > v1
            break
    pleines = [serie[k] for k in range(1, len(serie) - 1)
               if serie[k][1] >= serie[k - 1][1] and serie[k][1] > serie[k + 1][1]]
    pm = min(pleines, key=lambda p: abs(p[0] - minutes)) if pleines else None
    coef = None
    try:
        coefs = json.loads(_get(COEFF.format(port=port, jour=jour)))[0][0]
        coef = int(coefs[pleines.index(pm)] if len(coefs) == len(pleines) else max(coefs, key=int))
    except Exception:
        pass
    return {"hauteur": hauteur, "montante": montante, "pm": pm, "coef": coef}


def meteo(cam):
    """Vagues et vent actuels (Open-Meteo, sans clé) ; None si indisponible."""
    try:
        v = json.loads(_get(VAGUES.format(*cam["mer"])))["current"]
        w = json.loads(_get(VENT.format(*cam["lieu"])))["current"]
    except Exception:
        return None
    return {"vagues": v["wave_height"], "periode": v["wave_period"], "dir_vagues": v["wave_direction"],
            "houle": v["swell_wave_height"], "periode_houle": v["swell_wave_period"],
            "vent": w["wind_speed_10m"], "dir_vent": w["wind_direction_10m"], "rafales": w["wind_gusts_10m"]}


def conditions(cam, local, houle=True):
    """(capturer ?, description, marée ou None, météo ou None). houle=False : sans Open-Meteo."""
    maintenant = local.astimezone(timezone.utc)
    lever, coucher = soleil(local.date(), cam["lieu"])
    jour = lever - MARGE <= maintenant <= coucher + MARGE
    texte = "jour" if jour else "nuit"
    try:
        mr = maree(cam, local)
    except Exception as e:                  # SHOM indisponible : on capture quand même (de jour)
        mr, texte = None, f"{texte}, marée inconnue ({e})"
    if mr:
        texte += f", marée {mr['hauteur']:.2f} m"
        if mr["hauteur"] < cam["hauteur_min"]:
            return False, f"{texte} < {cam['hauteur_min']:.2f} m", mr, None
    mt = meteo(cam) if houle and jour else None
    if mt and cam["houle_min"] is not None:
        texte += f", vagues {mt['vagues']:.1f} m"
        if mt["vagues"] < cam["houle_min"]:
            return False, f"{texte} < {cam['houle_min']:.1f} m", mr, mt
    return jour, texte, mr, mt


def legende(cam, local, mr, mt, diffusion=None):
    lignes = [f"📍 {cam['nom']}",
              f"🗓 {JOURS[local.weekday()]} {local:%d/%m/%Y} à {local:%Hh%M}"]
    if diffusion and diffusion - local > timedelta(minutes=5):
        retard = round((diffusion - local).total_seconds() / 60)
        lignes.append(f"⏱ Diffusé par la caméra avec {retard} min de retard")
    if mr:
        ligne = f"🌊 Marée {'montante' if mr['montante'] else 'descendante'} : {_num(mr['hauteur'], 2)} m"
        if mr["pm"]:
            m, h = mr["pm"]
            ligne += f" · PM {int(m // 60):02d}h{int(m % 60):02d} ({_num(h, 2)} m)"
        if mr["coef"]:
            ligne += f" · coef {mr['coef']}"
        lignes.append(ligne)
    else:
        lignes.append("🌊 Marée : inconnue (SHOM indisponible)")
    if mt:
        lignes.append(f"🏄 Vagues {_num(mt['vagues'])} m · {_num(mt['periode'])} s · "
                      f"{ROSE[round(mt['dir_vagues'] / 22.5) % 16]} — houle {_num(mt['houle'])} m · "
                      f"{_num(mt['periode_houle'])} s")
        force = sum(mt["vent"] >= s for s in BEAUFORT)
        lignes.append(f"💨 Vent {ROSE[round(mt['dir_vent'] / 22.5) % 16]} {mt['vent']:.0f} km/h "
                      f"(force {force}) · rafales {mt['rafales']:.0f} km/h")
    return "\n".join(lignes)


def telegram(methode, champs, fichiers=()):
    """Appel de l'API du bot (secrets TELEGRAM_TOKEN et TELEGRAM_CHAT), fichiers envoyés en
    formulaire multipart écrit à la main pour rester sans dépendance."""
    jeton, chat = os.environ.get("TELEGRAM_TOKEN"), os.environ.get("TELEGRAM_CHAT")
    if not (jeton and chat):
        return "telegram non configuré"
    limite = "----capture" + os.urandom(8).hex()
    corps = bytearray()
    for nom, valeur in {"chat_id": chat, **champs}.items():
        corps += (f"--{limite}\r\nContent-Disposition: form-data; name=\"{nom}\"\r\n\r\n"
                  f"{valeur}\r\n").encode()
    for nom, f in fichiers:
        corps += (f"--{limite}\r\nContent-Disposition: form-data; name=\"{nom}\"; "
                  f"filename=\"{f.name}\"\r\nContent-Type: application/octet-stream\r\n\r\n").encode()
        corps += f.read_bytes() + b"\r\n"
    corps += f"--{limite}--\r\n".encode()
    req = urllib.request.Request(f"https://api.telegram.org/bot{jeton}/{methode}", data=bytes(corps),
                                 headers={"Content-Type": f"multipart/form-data; boundary={limite}"})
    try:
        with urllib.request.urlopen(req, timeout=120) as r:
            return "telegram ok" if json.load(r).get("ok") else "telegram refusé"
    except urllib.error.HTTPError as e:
        return f"telegram ÉCHEC ({e.code} {e.read().decode('utf-8', 'replace')[:200]})"


def envoyer_album(fichiers, texte, silencieux, taille):
    """Vidéo + images en un seul album (taille : largeur, hauteur de la vidéo envoyée) ; un seul
    fichier (caméra mobile : vidéo ou images seules) part en sendVideo / sendPhoto."""
    if len(fichiers) == 1:
        f, video = fichiers[0], fichiers[0].suffix == ".mp4"
        champs = {"caption": texte, "disable_notification": "true" if silencieux else "false"}
        if video:
            champs.update(supports_streaming="true", width=taille[0], height=taille[1])
        return telegram("sendVideo" if video else "sendPhoto", champs, [("video" if video else "photo", f)])
    media = []
    for i, f in enumerate(fichiers):
        if f.suffix == ".mp4":
            l, h = taille
            media.append({"type": "video", "media": f"attach://f{i}", "supports_streaming": True,
                          "width": l, "height": h, "duration": DUREE_VIDEO})
        else:
            media.append({"type": "photo", "media": f"attach://f{i}"})
    media[0]["caption"] = texte
    return telegram("sendMediaGroup", {"media": json.dumps(media, ensure_ascii=False),
                                       "disable_notification": "true" if silencieux else "false"},
                    [(f"f{i}", f) for i, f in enumerate(fichiers)])


def source_du_flux(cam):
    """Identifiant du flux lu dans la page (il peut changer, on le relit à chaque fois)."""
    m = re.search(r'"source":\s*"([^"]+)"', _get(cam["page"]))
    if not m:
        raise RuntimeError("identifiant du flux introuvable dans la page")
    return m.group(1)


class PasDeClip(Exception):
    """Rien de nouveau à capturer, sans que ce soit une panne (entre deux clips de la caméra)."""


class DejaEnvoye(PasDeClip):
    """Le clip (ou l'image) le plus récent est déjà dans la release du jour."""


class PasLeBonMoment(Exception):
    """Caméra mobile (tour) : ni vue serrée des rouleaux ni vue face à la mer dans le direct."""


def derniers_segments(master_url, duree, perime=False):
    # duree None : tous les segments de la playlist (~144 s), sans attendre
    """(URL de l'init, URL des derniers segments couvrant `duree` s, début du premier en UTC,
    (largeur, hauteur)).
    La caméra filme par clips d'environ 2 min 24 s : on prend le clip en cours, ou le dernier
    terminé s'il date de moins de FRAICHEUR (perime=True : quel que soit son âge). Un clip en cours
    trop court (redémarrage) : on attend qu'il se remplisse (2 min au plus)."""
    maintenant = datetime.now(timezone.utc)
    master = _get(master_url)
    variantes = [l for l in master.splitlines() if l and not l.startswith("#")]
    r = re.search(r"RESOLUTION=(\d+)x(\d+)", master)
    taille = (int(r.group(1)), int(r.group(2))) if r else (1280, 720)
    if not variantes:
        raise PasDeClip("aucun clip disponible (playlist principale vide)")
    base = master_url.rsplit("/", 1)[0] + "/"
    for _ in range(12):
        playlist = _get(base + variantes[0])
        segs, longueur, date = [], 0, None
        for l in playlist.splitlines():
            if l.startswith("#EXTINF:"):
                longueur = float(l[8:].split(",")[0])
            elif l.startswith("#EXT-X-PROGRAM-DATE-TIME:"):
                date = datetime.fromisoformat(l.split(":", 1)[1].replace("Z", "+00:00").replace("+0000", "+00:00"))
            elif l and not l.startswith("#"):
                segs.append((base + l, longueur, date))
        termine = "#EXT-X-ENDLIST" in playlist
        if not segs:
            raise PasDeClip("aucun clip disponible (playlist vide)")
        if termine and segs[-1][2] and not perime:
            age = maintenant - segs[-1][2] - timedelta(seconds=segs[-1][1])
            if age > FRAICHEUR:
                raise PasDeClip(f"pas de nouveau clip depuis {age.total_seconds() / 60:.0f} min")
        choisis, total = [], 0
        if duree is None:
            init = re.search(r'#EXT-X-MAP:URI="([^"]+)"', playlist).group(1)
            return base + init, [u for u, _, _ in segs], segs[0][2] or maintenant, taille
        for seg in reversed(segs):
            choisis.insert(0, seg)
            total += seg[1]
            if total >= duree - 0.5:
                init = re.search(r'#EXT-X-MAP:URI="([^"]+)"', playlist).group(1)
                return base + init, [u for u, _, _ in choisis], choisis[0][2] or maintenant, taille
        if termine:
            raise PasDeClip(f"clip trop court ({total:.0f} s)")
        time.sleep(12)
    raise RuntimeError(f"seulement {total:.0f} s disponibles dans la playlist")


def segments_disponibles(source, perime=False, duree=DUREE_VIDEO):
    """derniers_segments() sur le premier serveur de HOTES qui a un clip."""
    for hote in HOTES:
        try:
            return derniers_segments(FLUX.format(hote=hote, source=source), duree, perime)
        except PasDeClip as e:
            erreur = e
    raise erreur


CHIFFRES = json.loads((Path(__file__).parent / "chiffres.json").read_text(encoding="utf-8"))
ZONE_L, ZONE_H, GX, GY = 900, 90, 10, 16   # zone de l'heure incrustée (en haut à gauche), grille


def heure_incrustee(image):
    """Heure de prise de vue lue sur l'image (« AAAA-MM-JJ HH:MM:SS » incrusté par la caméra), par
    comparaison des chiffres à des modèles (chiffres.json) ; None si illisible. La caméra diffuse
    parfois ses clips avec beaucoup de retard : l'heure du flux n'est pas celle de la prise de vue."""
    f = subprocess.run([_ffmpeg(), "-v", "error", "-i", str(image), "-vf",
                        f"crop={ZONE_L}:{ZONE_H}:0:0,format=gray", "-f", "rawvideo", "-"],
                       capture_output=True).stdout
    if len(f) < ZONE_L * ZONE_H:
        return None
    blanc = [[f[y * ZONE_L + x] > 200 for x in range(ZONE_L)] for y in range(ZONE_H)]
    colonnes = [any(blanc[y][x] for y in range(ZONE_H)) for x in range(ZONE_L)]
    texte, debut = "", None
    for x in range(ZONE_L + 1):
        allume = x < ZONE_L and colonnes[x]
        if allume and debut is None:
            debut = x
        if allume or debut is None:
            continue
        x0, x1, debut = debut, x, None
        lignes = [y for y in range(ZONE_H) if any(blanc[y][x0:x1])]
        y0, y1 = lignes[0], lignes[-1] + 1
        if not (36 <= y1 - y0 <= 48 and 10 <= x1 - x0 <= 32):    # « - », « : », taches du ciel
            continue
        v = []
        for gy in range(GY):
            for gx in range(GX):
                xa, xb = x0 + (x1 - x0) * gx // GX, x0 + (x1 - x0) * (gx + 1) // GX
                ya, yb = y0 + (y1 - y0) * gy // GY, y0 + (y1 - y0) * (gy + 1) // GY
                xb, yb = max(xb, xa + 1), max(yb, ya + 1)
                v.append(round(sum(blanc[y][x] for y in range(ya, yb) for x in range(xa, xb))
                               / ((xb - xa) * (yb - ya)) * 9))
        texte += min(CHIFFRES, key=lambda k: sum(abs(int(a) - b) for a, b in zip(CHIFFRES[k][1], v))
                     + 3 * abs(CHIFFRES[k][0] - (x1 - x0)))
    try:
        heure = datetime.strptime(texte, "%Y%m%d%H%M%S").replace(
            tzinfo=datetime.now(timezone.utc).astimezone(PARIS).tzinfo)
    except ValueError:
        return None
    maintenant = datetime.now(timezone.utc).astimezone(PARIS)
    return heure if maintenant - timedelta(days=2) < heure < maintenant + timedelta(minutes=5) else None


def telecharger(cam, sortie, perime=False, duree=DUREE_VIDEO):
    """Derniers segments du direct assemblés en sortie/en_cours.mp4 : (vidéo, début UTC, taille)."""
    brut, video = sortie / "en_cours_brut.mp4", sortie / "en_cours.mp4"
    for essai in (1, 2):                    # 2e essai si le flux redémarrait pendant le téléchargement
        init, segs, debut, taille = segments_disponibles(source_du_flux(cam), perime, duree)
        with open(brut, "wb") as f:         # init + fragments = MP4 fragmenté
            f.write(_get(init, True))
            for url in segs:
                f.write(_get(url, True))
        # copie sans réencodage : remet le temps à zéro (le brut garde l'horloge du direct)
        r = subprocess.run([_ffmpeg(), "-v", "error", "-y", "-i", str(brut), "-c", "copy",
                            "-movflags", "+faststart", str(video)], capture_output=True, text=True)
        brut.unlink()
        if r.returncode == 0:
            return video, debut, taille
        if essai == 2:
            raise RuntimeError(f"vidéo illisible ({r.stderr.strip()[-150:]})")
        time.sleep(15)


def capture(cam, sortie, deja=(), perime=False):
    """(fichiers, heure de prise de vue, heure de diffusion, taille), en heure locale. Nom des
    fichiers = ID + heure de prise de vue (lue sur l'image, sinon celle du flux), pour reconnaître
    un clip déjà envoyé (`deja` : noms des fichiers de la release du jour et des secours déjà
    envoyés)."""
    if cam["tour"]:
        return capture_tour(cam, sortie, deja)
    video, debut, taille = telecharger(cam, sortie, perime)
    images = []
    for i in range(NB_IMAGES):
        image = sortie / f"en_cours_{i + 1}.jpg"
        subprocess.run([_ffmpeg(), "-v", "error", "-y", "-ss", str(i * ECART), "-i", str(video),
                        "-frames:v", "1", "-q:v", "2", str(image)], check=True)
        images.append(image)
    diffusion = debut.astimezone(PARIS)
    heure = (cam["heure_incrustee"] and heure_incrustee(images[0])) or diffusion
    nom = f"{cam['id']}_{heure:%Y-%m-%d_%Hh%M}"
    if f"{nom}.mp4" in deja:
        for f in [video] + images:
            f.unlink()
        raise DejaEnvoye(f"clip de {heure:%Hh%M} déjà envoyé")
    fichiers = [video.replace(sortie / f"{nom}.mp4")]
    fichiers += [im.replace(sortie / f"{nom}_{i + 1}.jpg") for i, im in enumerate(images)]
    return fichiers, heure, diffusion, taille


def _vignettes(video, taille, couleur=False):
    """Une vignette par seconde de la vidéo (octets bruts, gris ou RVB)."""
    l, h = taille
    brut = subprocess.run([_ffmpeg(), "-v", "error", "-i", str(video), "-vf", f"fps=1,scale={l}:{h}",
                           "-pix_fmt", "rgb24" if couleur else "gray", "-f", "rawvideo", "-"],
                          capture_output=True, check=True).stdout
    n = l * h * (3 if couleur else 1)
    return [brut[i:i + n] for i in range(0, len(brut) - n + 1, n)]


def _centre_reduit(v):
    m = sum(v) / len(v)
    e = math.sqrt(sum((p - m) ** 2 for p in v) / len(v)) or 1
    return [(p - m) / e for p in v]


def _bas(vignette):
    """Bas de la vignette grise (sans le ciel)."""
    return vignette[int(VIGNETTE[1] * HAUT) * VIGNETTE[0]:]


def vues_serrees(gris, reperes):
    """Pour chaque seconde : la vue ressemble-t-elle à une des vues serrées de référence ?"""
    refs = [_centre_reduit(_bas(r)) for r in reperes]
    res = []
    for f in gris:
        v = _centre_reduit(_bas(f))
        res.append(max(sum(a * b for a, b in zip(v, r)) / len(v) for r in refs) >= SERRE_SEUIL)
    return res


def face_a_la_mer(f, bandes=8):
    """Vignette RVB face à la mer : dans chacune des `bandes` verticales, du sable en bas puis de
    l'eau au-dessus, et le rivage à la même hauteur partout (à 3/36 près), donc horizontal.
    Écarte les vues obliques sur la plage, les dunes, la forêt et la nuit."""
    l, h = COULEUR
    lb, rivages = l // bandes, []
    sable = lambda c: c[0] > c[1] + 25 and c[0] > 90      # (rouge, bleu) moyens d'une ligne
    eau = lambda c: c[1] >= c[0]
    for k in range(bandes):
        lignes = []
        for y in range(h):
            r = b = 0
            for x in range(k * lb, (k + 1) * lb):
                i = (y * l + x) * 3
                r, b = r + f[i], b + f[i + 2]
            lignes.append((r / lb, b / lb))
        y = h - 1
        while y >= 0 and sable(lignes[y]):
            y -= 1
        if h - 1 - y < 3:
            return False
        rivage = next((z for z in range(y, max(y - 7, -1), -1) if eau(lignes[z])), None)
        if rivage is None or sum(eau(lignes[z]) for z in range(max(rivage - 6, 0), rivage + 1)) < 5:
            return False
        rivages.append(rivage)
    return max(rivages) - min(rivages) <= 3


def plus_longue(oui, duree_min):
    """(première, dernière seconde) de la plus longue suite de True, si elle dure assez."""
    meilleure, debut = None, None
    for i, v in enumerate(list(oui) + [False]):
        if v and debut is None:
            debut = i
        elif not v and debut is not None:
            if i - debut >= duree_min and (not meilleure or i - debut > meilleure[1] - meilleure[0] + 1):
                meilleure = (debut, i - 1)
            debut = None
    return meilleure


def capture_tour(cam, sortie, deja):
    """Caméra mobile : on prend tout le direct disponible (~144 s), vidéo de DUREE_VIDEO autour de
    la vue serrée des rouleaux si elle y est, NB_IMAGES images pendant la vue face à la mer si elle
    y est. Même retour que capture()."""
    tour, debut, taille = telecharger(cam, sortie, duree=None)
    try:
        reperes = [base64.b64decode(r) for r in json.loads(REPERES.read_text(encoding="utf-8"))[cam["id"]]]
        gris = _vignettes(tour, VIGNETTE)
        n = len(gris)
        serre = plus_longue(vues_serrees(gris, reperes), SERRE_DUREE)
        mer = plus_longue([face_a_la_mer(f) for f in _vignettes(tour, COULEUR, True)], MER_DUREE)
        brute = not (serre or mer)
        t0 = 0 if brute else min(x[0] for x in (serre, mer) if x)
        heure = (debut + timedelta(seconds=t0)).astimezone(PARIS)
        nom = f"{cam['id']}_{heure:%Y-%m-%d_%Hh%M}"
        if brute:
            # filet de sécurité : la reconnaissance peut échouer (lumière, grande marée, vagues) ;
            # tout le direct disponible part alors tel quel, une fois par heure au plus, avec des
            # images réparties (la vidéo entière, dans la release, sert aussi à régler la détection)
            recentes = [heure_du_nom(d) for d in deja if d.startswith(cam["id"] + "_")]
            if any(h and timedelta(0) <= heure - h < BRUT for h in recentes):
                raise PasLeBonMoment(f"ni vue serrée des rouleaux ni vue face à la mer dans les {n} s du direct")
            NON_RECONNUE.add(cam["id"])
            video = sortie / f"{nom}.mp4"
            shutil.copyfile(tour, video)
            fichiers = [video]
            for i in range(NB_IMAGES):
                image = sortie / f"{nom}_{i + 1}.jpg"
                subprocess.run([_ffmpeg(), "-v", "error", "-y", "-ss", f"{(i + 0.5) * n / NB_IMAGES:.1f}",
                                "-i", str(tour), "-frames:v", "1", "-q:v", "2", str(image)], check=True)
                fichiers.append(image)
            return fichiers, heure, heure, taille
        if f"{nom}.mp4" in deja or f"{nom}_1.jpg" in deja:
            raise DejaEnvoye(f"capture de {heure:%Hh%M} déjà envoyée")
        fichiers = []
        if serre:                           # centrée sur la vue serrée, début sur une image clé (2 s)
            d = min(DUREE_VIDEO, n)
            depart = int(min(max(0, (serre[0] + serre[1] + 1) / 2 - d / 2), n - d)) // 2 * 2
            video = sortie / f"{nom}.mp4"
            subprocess.run([_ffmpeg(), "-v", "error", "-y", "-ss", str(depart), "-i", str(tour), "-t", str(d),
                            "-c", "copy", "-movflags", "+faststart", str(video)], check=True)
            fichiers.append(video)
        if mer:                             # réparties au milieu de la vue mer, ECART s au plus
            a, b = mer
            pas = min(ECART, (b - a) / (NB_IMAGES - 1))
            for i in range(NB_IMAGES):
                image = sortie / f"{nom}_{i + 1}.jpg"
                t = a + ((b - a) - pas * (NB_IMAGES - 1)) / 2 + i * pas + 0.5
                subprocess.run([_ffmpeg(), "-v", "error", "-y", "-ss", f"{t:.1f}", "-i", str(tour),
                                "-frames:v", "1", "-q:v", "2", str(image)], check=True)
                fichiers.append(image)
        return fichiers, heure, heure, taille
    finally:
        tour.unlink()


def video_telephone(cam, video, taille):
    """Zone cadrage de la vidéo, réencodée en 1280 px de large (fichier séparé, pour Telegram) :
    (fichier, taille)."""
    x, y, l, h = cam["cadrage"]
    sortie = video.with_name(video.stem + "_tel.mp4")
    subprocess.run([_ffmpeg(), "-v", "error", "-y", "-i", str(video), "-vf",
                    f"crop=iw*{l}:ih*{h}:iw*{x}:ih*{y},scale=1280:-2", "-c:v", "libx264",
                    "-preset", "veryfast", "-crf", "26", "-an", "-movflags", "+faststart", str(sortie)],
                   check=True)
    return sortie, (1280, round(1280 * h * taille[1] / (l * taille[0])) // 2 * 2)


def _gris(image):
    """Image réduite à 64x32 niveaux de gris (octets bruts)."""
    return subprocess.run([_ffmpeg(), "-v", "error", "-i", str(image), "-vf", "scale=64:32,format=gray",
                           "-f", "rawvideo", "-"], capture_output=True, check=True).stdout


def inutile(images):
    """Raison de jeter la capture (image noire, ou figée entre la première et la dernière image),
    sinon None."""
    a, b = _gris(images[0]), _gris(images[-1])
    if sum(a) / len(a) < 25:
        return "image noire"
    if sum(abs(p - q) for p, q in zip(a, b)) / len(a) < 0.05:
        return "image figée"
    return None


def timelapse(images, sortie):
    """Timelapse (8 images/s, 1920 px au plus) des images d'une journée, une par webcam, envoyé au
    bot en silence."""
    for cam in WEBCAMS:
        liste = sorted(images.glob(f"{cam['id']}_*_[1-9].jpg"))
        if len(liste) < NB_IMAGES * 2:
            print(f"{cam['id']} : {len(liste)} images, pas de timelapse")
            continue
        date = liste[0].name[len(cam["id"]) + 1:][:10]
        jour = datetime.strptime(date, "%Y-%m-%d")
        sortie.mkdir(parents=True, exist_ok=True)
        concat, video = sortie / "images.txt", sortie / f"{cam['id']}_{date}_timelapse.mp4"
        concat.write_text("".join(f"file '{p.resolve().as_posix()}'\nduration 0.125\n" for p in liste)
                          + f"file '{liste[-1].resolve().as_posix()}'\n", encoding="utf-8")
        subprocess.run([_ffmpeg(), "-v", "error", "-y", "-f", "concat", "-safe", "0", "-i", str(concat),
                        "-vf", "scale='min(1920,iw)':-2,format=yuv420p", "-r", "25", "-c:v", "libx264",
                        "-preset", "veryfast", "-crf", "23", "-movflags", "+faststart", str(video)],
                       check=True)
        concat.unlink()
        texte = (f"🎞 {cam['nom']}\nTimelapse du {JOURS[jour.weekday()]} {jour:%d/%m/%Y} — "
                 f"{len(liste) // NB_IMAGES} captures")
        etat = telegram("sendVideo", {"caption": texte, "supports_streaming": "true",
                                      "disable_notification": "true"}, [("video", video)])
        print(f"{video.name}  {len(liste)} images  {etat}")


def image_fixe(cam, sortie, deja):
    """Dernière image fixe publiée par Viewsurf (media.jpg) : ([fichier], heure locale)."""
    req = urllib.request.Request(cam["image_fixe"], headers=UA)
    with urllib.request.urlopen(req, timeout=30) as r:
        heure = parsedate_to_datetime(r.headers["Last-Modified"]).astimezone(PARIS)
        nom = f"{cam['id']}_{heure:%Y-%m-%d_%Hh%M}_fixe.jpg"
        if nom in deja:
            raise DejaEnvoye(f"image de {heure:%Hh%M} déjà envoyée")
        (sortie / nom).write_bytes(r.read())
    return [sortie / nom], heure


def secours(cam, sortie, deja, local, mr, mt, raison, silencieux=False):
    """Marée bonne mais pas de clip récent : envoie le dernier clip encore en ligne, sinon la
    dernière image fixe, avec une alerte (une seule fois par clip ou image : ils vont dans la
    release du jour et `deja` les reconnaît). (fichiers, état)."""
    try:
        try:
            if cam["tour"]:                 # direct continu : pas de clip plus ancien à reprendre
                raise PasDeClip("caméra mobile")
            (fichiers, heure, _, taille), quoi = capture(cam, sortie, deja, perime=True), "Dernier clip"
        except DejaEnvoye:
            raise
        except PasDeClip:
            (fichiers, heure), quoi = image_fixe(cam, sortie, deja), "Dernière image"
    except DejaEnvoye as e:
        return [], f"{raison}, secours déjà envoyé ({e})"
    except Exception as e:
        return [], f"{raison}, secours impossible ({e})"
    texte = (f"⚠️ Pas de clip récent de la caméra alors que la marée est bonne.\n"
             f"{quoi} disponible : {JOURS[heure.weekday()]} {heure:%d/%m à %Hh%M}\n\n"
             + legende(cam, local, mr, mt))
    if fichiers[0].suffix == ".mp4":
        etat = envoyer_album(fichiers, texte, silencieux=silencieux, taille=taille)
    else:
        etat = telegram("sendPhoto", {"caption": texte, "disable_notification": str(silencieux).lower()},
                        [("photo", fichiers[0])])
    return fichiers, f"{raison}, secours : {quoi.lower()} de {heure:%d/%m %Hh%M}, {etat}"


def heure_du_nom(nom):
    """Heure locale lue dans un nom de fichier ID_AAAA-MM-JJ_HHhMM..., sinon None."""
    m = re.search(r"_(\d{4}-\d{2}-\d{2})_(\d{2})h(\d{2})", nom)
    if not m:
        return None
    h = datetime.strptime(f"{m[1]} {m[2]}:{m[3]}", "%Y-%m-%d %H:%M")
    return h.replace(tzinfo=PARIS) if PARIS else h.astimezone()


def traiter(cam, local, sortie, deja, force):
    """Une webcam : (ligne de journal, capture envoyée ?, échec ?)."""
    ok, texte, mr, mt = conditions(cam, local)
    if not (ok or force):
        return f"{cam['id']}  {texte}  rien à faire", False, False
    heure, diffusion, envoye_secours = local, None, False
    try:
        (fichiers, heure, diffusion, taille), etat = capture(cam, sortie, deja), "ok"
    except DejaEnvoye as e:
        fichiers, etat = [], f"rien de nouveau ({e})"
    except PasLeBonMoment as e:
        fichiers, etat = [], f"rien à envoyer ({e})"
    except PasDeClip as e:
        # marée bonne mais pas de clip récent : dernier clip ou dernière image + alerte
        fichiers, etat = secours(cam, sortie, deja, local, mr, mt, f"pas de clip récent ({e})", force)
        envoye_secours = True
        if fichiers:                        # mémorisé par le workflow (tag envoye-NOM) : jamais renvoyé
            with open(sortie / "secours.txt", "a", encoding="utf-8") as f:
                f.write(fichiers[0].name + "\n")
    except Exception as e:
        fichiers, etat = [], f"ÉCHEC ({e})"
    images = [f for f in fichiers if f.suffix == ".jpg"]
    raison = inutile(images) if len(images) > 1 and not force and not envoye_secours else None
    if raison:
        for f in fichiers:
            f.unlink()
        fichiers, etat = [], f"jetée ({raison})"
    envoye = bool(fichiers) and not envoye_secours
    if envoye:
        # première capture de la marée (le lancement précédent n'aurait pas capturé) : avec son
        premiere = not force and not conditions(cam, local - INTERVALLE, houle=False)[0]
        if cam["tour"] and not force:       # caméra mobile : rien d'envoyé depuis 3 h (cette marée)
            recents = [heure_du_nom(d) for d in deja if d.startswith(cam["id"] + "_")]
            premiere = not any(h and timedelta(0) <= local - h < timedelta(hours=3) for h in recents)
        envoi = fichiers
        if cam["cadrage"]:
            video, taille = video_telephone(cam, fichiers[0], taille)
            envoi = [video] + fichiers[1:]
        texte_album = legende(cam, heure, mr, mt, diffusion)
        if cam["id"] in NON_RECONNUE:
            texte_album += "\n🔎 Vues non reconnues : capture brute des 2 min du direct"
            etat += " (brute)"
        etat += ", " + envoyer_album(envoi, texte_album, not premiere, taille)
        etat += ", avec son" if premiere else ", silencieux"
    ligne = f"{cam['id']}  {texte}  {etat}  {json.dumps([f.name for f in fichiers], ensure_ascii=False)}"
    return ligne, envoye, "ÉCHEC" in etat


def main():
    """--verifier n'écrit que capturer=true/false (dans $GITHUB_OUTPUT sous GitHub Actions),
    pour n'installer ffmpeg que si une capture est nécessaire."""
    arg = sys.argv
    sortie = Path(arg[arg.index("--sortie") + 1]) if "--sortie" in arg else Path("sortie")
    if "--reperes" in arg:                  # --reperes VIDEO ID T1,T2,... : vues serrées de référence
        video, ident, temps = arg[arg.index("--reperes") + 1:arg.index("--reperes") + 4]
        gris = _vignettes(Path(video), VIGNETTE)
        tout = json.loads(REPERES.read_text(encoding="utf-8")) if REPERES.exists() else {}
        tout[ident] = [base64.b64encode(gris[int(t)]).decode() for t in temps.split(",")]
        REPERES.write_text(json.dumps(tout, indent=1) + "\n", encoding="utf-8")
        return print(f"{REPERES.name} : {ident}, {len(tout[ident])} vues")
    if "--timelapse" in arg:
        return timelapse(Path(arg[arg.index("--timelapse") + 1]), sortie)
    force = "--force" in arg
    cams = [c for c in WEBCAMS if "--webcam" not in arg or c["id"] == arg[arg.index("--webcam") + 1]]
    local = datetime.now(timezone.utc).astimezone(PARIS)
    if "--verifier" in arg:
        capturer = force
        for cam in cams:
            ok, texte, _, _ = conditions(cam, local)
            capturer = capturer or ok
            print(f"{local:%Y-%m-%d %H:%M}  {cam['id']}  {texte}  -> {'capture' if ok else 'rien à faire'}")
        if "GITHUB_OUTPUT" in os.environ:
            with open(os.environ["GITHUB_OUTPUT"], "a") as f:
                f.write(f"capturer={'true' if capturer else 'false'}\n")
        return
    sortie.mkdir(parents=True, exist_ok=True)
    deja = os.environ.get("DEJA_ENVOYES", "").split()
    resultats = [traiter(cam, local, sortie, deja, force) for cam in cams]
    if any(envoye for _, envoye, _ in resultats) and "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:    # message de reprise après une panne
            f.write("envoye=true\n")
    with open(sortie / "capture.log", "a", encoding="utf-8") as log:
        for ligne, _, _ in resultats:
            print(f"{local:%Y-%m-%d %H:%M:%S}  {ligne}")
            log.write(f"{local:%Y-%m-%d %H:%M:%S}  {ligne}\n")
    if any(echec for _, _, echec in resultats):   # capture ou envoi Telegram : alerte côté workflow
        sys.exit(1)


if __name__ == "__main__":
    main()

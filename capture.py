"""Captures des webcams Viewsurf de WEBCAMS (ffmpeg + Python pur).

  python capture.py --verifier              -> capturer=true/false (jour, marée, houle)
  python capture.py                         -> capture les webcams dont les conditions sont remplies
  python capture.py --force                 -> capture quoi qu'il arrive, sans filtre (test)
  python capture.py --timelapse IMAGES      -> timelapse des images d'une journée (une par webcam)
  python capture.py --muet                  -> alerte si une caméra n'a rien envoyé de la journée (soir)
  python capture.py --resume                -> créneaux de capture du lendemain, en un message (soir)
  options : --sortie DOSSIER (défaut : sortie), --webcam ID (une seule webcam)

Lancé par GitHub Actions (.github/workflows/capture.yml et timelapse.yml), ou à la main ; un seul
lancement traite toutes les webcams (quota de minutes). Conditions, par webcam : il fait jour
(du lever au coucher du soleil, MARGE près), la hauteur d'eau au port de référence atteint
hauteur_min si elle est définie (aucune caméra depuis le 29/11/2026 : on capture à toute marée) et,
si houle_min est défini, la hauteur des vagues Open-Meteo l'atteint aussi (si Open-Meteo ne
répond pas, on capture quand même). Hauteur d'eau : niveau de la mer prévu par Open-Meteo, recalé
sur les hauteurs SHOM du port (le SHOM refuse les demandes du bot depuis le 20/11/2026).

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
les ~2 min disponibles, la vidéo (DUREE_VIDEO) seulement autour du zoom sur les rouleaux au nord,
reconnu aux sauts de zoom de la caméra (x2 puis x0,5, quel que soit le temps), et une seule image, face
à la mer ; si aucune des deux vues n'y est, rien n'est envoyé (le lancement suivant tombera ailleurs
dans le tour). Quand aucune vidéo du zoom n'est partie depuis 3 h, le lancement attend le zoom en
relisant le direct (10 min au plus, les mois où HORAIRES le permet et s'il reste assez de minutes
GitHub Actions pour finir le mois ; 2 attentes vaines par jour au plus, notées par un fichier
ID_..._attente.txt dans la release du jour).

À chaque lancement, --verifier regarde aussi si chaque caméra diffuse : un message quand elle est
coupée depuis 24 h (tag coupee-ID), un autre dès qu'elle rediffuse.

Sortie : DOSSIER/ID_AAAA-MM-JJ_HHhMM.mp4 et ID_AAAA-MM-JJ_HHhMM_1..5.jpg (heure de prise de vue,
lue sur l'image quand la caméra l'incruste), une ligne de journal par lancement dans DOSSIER/capture.log.
Si TELEGRAM_TOKEN et TELEGRAM_CHAT sont définis, l'album (date, marée, vagues, vent en légende)
est envoyé au bot Telegram (configuration : config_telegram.py) ; seule la première capture
d'une marée fait sonner le téléphone, les suivantes (et les tests --force) arrivent en silence.
"""
import json, math, os, re, shutil, subprocess, sys, time, urllib.error, urllib.request
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path

WEBCAMS = [
    {"id": "la-tranche", "nom": "La Tranche-sur-Mer — embarcadère",
     "page": "https://pv.viewsurf.com/2094/La-Tranche-sur-mer-Embarcadere",
     "image_fixe": "https://filmspv.viewsurf.com/latranchesurmer02_live/media.jpg",
     "port": "L'Aiguillon-sur-Mer", "maree": (46.29, -1.46, 4.25, 1.11, 1.00),
     "hauteur_min": None, "houle_min": 1.0,
     "lieu": (46.345, -1.433), "mer": (46.33, -1.45), "heure_incrustee": True, "cadrage": None,
     "tour": False},
    {"id": "coubre", "nom": "La Tremblade — phare de la Coubre",
     "page": "https://pv.viewsurf.com/1830/La-Tremblade-Phare-de-la-Coubre-Cote-Sauvage",
     "image_fixe": "https://filmspv.viewsurf.com/cotesauvage_live.stream/media.jpg",
     "port": "La Palmyre", "maree": (45.68, -1.27, 3.61, 0.96, 0.75),
     "hauteur_min": None, "houle_min": None,
     "lieu": (45.695, -1.231), "mer": (45.68, -1.27), "heure_incrustee": False, "cadrage": None,
     "tour": True},
]
# maree : (lat, lon, a, b, décalage en h) : hauteur au port = a + b x niveau Open-Meteo au point
# (lat, lon) décalage heures plus tôt, recalé le 27/11/2026 sur les hauteurs SHOM du 9 au 19/11
# (écart type 0,19 m à L'Aiguillon, 0,11 m à La Palmyre ; même décision que le SHOM 97-98 % du temps) ;
# hauteur_min : m au-dessus du zéro des cartes au port, None = toute marée (anciens seuils, jusqu'au
# 29/11/2026 : 4,00 m à L'Aiguillon pour La Tranche, 3,40 m à La Palmyre pour la Coubre) ; houle_min : m de vagues (Open-Meteo),
# None = pas de condition ; lieu : soleil et vent ; mer : vagues ; heure_incrustee : la caméra écrit
# l'heure de prise de vue sur l'image ; cadrage : (x, y, largeur, hauteur) en fractions de l'image,
# vidéo recadrée 1280 px pour le téléphone, None = vidéo entière ; tour : caméra mobile qui fait le
# tour de plusieurs vues en ~12 min (direct continu) : vidéo seulement autour de la vue serrée
# (zoom) sur les rouleaux au nord, une seule image, face à la mer (voir capture_tour)
FLUX = "https://{hote}.quanteec.com/contents/encodings/live/{source}/master.m3u8"
HOTES = ["ds2-cache", "ds1-cache"]   # le lecteur du site passe de l'un à l'autre
NIVEAU = ("https://marine-api.open-meteo.com/v1/marine?latitude={0}&longitude={1}"
          "&hourly=sea_level_height_msl&timezone=Europe%2FParis&start_date={2}&end_date={3}")
VAGUES = ("https://marine-api.open-meteo.com/v1/marine?latitude={0}&longitude={1}"
          "&current=wave_height,wave_direction,wave_period,swell_wave_height,swell_wave_period")
PREVISION = ("https://marine-api.open-meteo.com/v1/marine?latitude={0}&longitude={1}"
             "&hourly=wave_height&timezone=Europe%2FParis&forecast_days=3")
VENT = ("https://api.open-meteo.com/v1/forecast?latitude={0}&longitude={1}"
        "&current=wind_speed_10m,wind_direction_10m,wind_gusts_10m")
DUREE_VIDEO = 60                    # s
NB_IMAGES, ECART = 5, 10            # 5 images espacées de 10 s
INTERVALLE = timedelta(minutes=15)  # écart entre deux lancements (première capture d'une marée)
FRAICHEUR = timedelta(minutes=30)   # âge maximal du dernier clip terminé de la caméra
MARGE = timedelta(0)                # captures du lever au coucher du soleil (marge autour)
MUET = 12                           # lancements favorables (3 h) sans aucune capture du jour : alerte
COUPURE = timedelta(hours=24)       # caméra sans nouveau clip depuis ce délai : signalée coupée
# par mois : (première heure, dernière heure) des lancements de cron-job.org (toutes les 15 min) et
# attente maximale (s) du zoom d'une caméra mobile ; 0 = les autres mois. L'attente consomme des
# minutes GitHub Actions : illimitées depuis que le dépôt est public (29/11/2026) ; si QUOTA est
# rétabli (dépôt privé : 2 000 par mois), elle n'est possible que s'il reste assez de minutes.
HORAIRES = {0: (6, 22, 600)}        # cron-job.org : toute l'année de 6h à 22h45 ; capture.py garde le jour
ESSAIS = 2                          # attentes du zoom restées vaines, par jour, au plus
QUOTA, RESERVE, MINUTES = None, 100, 1.6    # minutes Actions par mois (None : dépôt public, illimité depuis le 29/11/2026), marge, coût moyen d'un lancement (mesuré en novembre 2026)
RECOUVREMENT = 30                   # s communes à deux lectures successives du direct pendant l'attente
# caméra mobile (tour) : le zoom sur les rouleaux au nord est reconnu à ses sauts de zoom (x2 à
# l'entrée, x0,5 à la sortie, en 1 à 3 s), la vue face à la mer aux couleurs (sable / eau)
VIGNETTE = (96, 54)                  # vignettes grises, une par seconde
SAUT = 7                             # différence moyenne entre deux secondes qui signale un saut de vue
ZOOM_MAX, ZOOM_AVANT = 40, 25        # s de zoom gardées après un zoom avant / avant un zoom arrière
SERRE_DUREE = 8                      # durée minimale (s) d'un passage zoomé
COULEUR, MER_DUREE = (64, 36), 5     # vignettes couleur ; durée minimale face à la mer (s)
DUREES = {}                          # durée (s) des vidéos qui ne font pas DUREE_VIDEO, par nom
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
    for essai in (1, 2):                    # une coupure réseau passagère : un 2e essai
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=30) as r:
                data = r.read()
            break
        except urllib.error.HTTPError:
            raise
        except (urllib.error.URLError, ConnectionError, TimeoutError):
            if essai == 2:
                raise
            time.sleep(3)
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


def _catmull(v, t):
    """Valeur au temps t (en heures, fractionnaire) d'une série horaire, lissée (Catmull-Rom)."""
    i = int(t // 1)
    u = t - i
    p0, p1, p2, p3 = v[max(i - 1, 0)], v[i], v[min(i + 1, len(v) - 1)], v[min(i + 2, len(v) - 1)]
    return 0.5 * (2 * p1 + (p2 - p0) * u + (2 * p0 - 5 * p1 + 4 * p2 - p3) * u * u
                  + (3 * p1 - p0 - 3 * p2 + p3) * u ** 3)


def serie_maree(cam, jour):
    """Hauteurs d'eau prévues au port, toutes les 5 min du jour (date) : [(minutes, hauteur)]."""
    cle = cam["id"], f"{jour:%Y-%m-%d}"
    if cle not in _series:
        lat, lon, a, b, decalage = cam["maree"]
        veille, lendemain = jour - timedelta(days=1), jour + timedelta(days=1)
        v = json.loads(_get(NIVEAU.format(lat, lon, f"{veille:%Y-%m-%d}", f"{lendemain:%Y-%m-%d}")))
        v = v["hourly"]["sea_level_height_msl"]
        if None in v[12:60]:
            raise RuntimeError("niveau de la mer indisponible")
        _series[cle] = [(m, round(a + b * _catmull(v, 24 + m / 60 - decalage), 2)) for m in range(0, 1440, 5)]
    return _series[cle]


def pleines_mers(serie):
    """Pleines mers d'une série (minutes, hauteur) : les maxima sur 3 h de part et d'autre (écarte les
    petites bosses de la courbe lissée à basse mer)."""
    return [serie[k] for k in range(1, len(serie) - 1)
            if serie[k][1] >= max(v for _, v in serie[max(0, k - 36):k + 37]) and serie[k][1] > serie[k + 1][1]]


def maree(cam, local):
    """Marée prévue à l'heure légale `local` : hauteur interpolée (5 min), sens, pleine mer la plus
    proche (heure, hauteur) ; pas de coefficient (None), le SHOM ne répondant plus."""
    serie = serie_maree(cam, local.date())
    minutes = local.hour * 60 + local.minute + local.second / 60
    hauteur, montante = serie[-1][1], False
    for (m1, v1), (m2, v2) in zip(serie, serie[1:]):
        if m1 <= minutes <= m2:
            hauteur, montante = v1 + (v2 - v1) * (minutes - m1) / (m2 - m1), v2 > v1
            break
    pleines = pleines_mers(serie)
    pm = min(pleines, key=lambda p: abs(p[0] - minutes)) if pleines else None
    return {"hauteur": hauteur, "montante": montante, "pm": pm, "coef": None}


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
    except Exception as e:                  # marée indisponible : on capture quand même (de jour)
        mr, texte = None, f"{texte}, marée inconnue ({e})"
    if mr:
        texte += f", marée {mr['hauteur']:.2f} m"
        if cam["hauteur_min"] is not None and mr["hauteur"] < cam["hauteur_min"]:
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
        ligne = f"🌊 Marée {'montante' if mr['montante'] else 'descendante'} : ≈ {_num(mr['hauteur'], 1)} m"
        if mr["pm"]:
            m, h = mr["pm"]
            ligne += f" · PM ≈ {int(m // 60):02d}h{int(m % 60):02d} ({_num(h, 1)} m)"
        if mr["coef"]:
            ligne += f" · coef {mr['coef']}"
        lignes.append(ligne)
    else:
        lignes.append("🌊 Marée : inconnue (Open-Meteo indisponible)")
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
            champs.update(supports_streaming="true", width=taille[0], height=taille[1],
                          duration=DUREES.get(f.name, DUREE_VIDEO))
        return telegram("sendVideo" if video else "sendPhoto", champs, [("video" if video else "photo", f)])
    media = []
    for i, f in enumerate(fichiers):
        if f.suffix == ".mp4":
            l, h = taille
            media.append({"type": "video", "media": f"attach://f{i}", "supports_streaming": True,
                          "width": l, "height": h, "duration": DUREES.get(f.name, DUREE_VIDEO)})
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


def capture(cam, sortie, deja=(), perime=False, attente=0):
    """(fichiers, heure de prise de vue, heure de diffusion, taille), en heure locale. Nom des
    fichiers = ID + heure de prise de vue (lue sur l'image, sinon celle du flux), pour reconnaître
    un clip déjà envoyé (`deja` : noms des fichiers de la release du jour et des secours déjà
    envoyés)."""
    if cam["tour"]:
        return capture_tour(cam, sortie, deja, attente)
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


def _ressemblance(a, b, zoom, dx, dy):
    """Corrélation entre la vignette grise b et la vignette a agrandie `zoom` fois autour du centre
    puis décalée de (dx, dy)."""
    l, h = VIGNETTE
    xs, ys = [], []
    for y in range(4, h - 4, 2):
        ya = int(h / 2 + (y - h / 2) / zoom + dy)
        if not 0 <= ya < h:
            continue
        for x in range(4, l - 4, 2):
            xa = int(l / 2 + (x - l / 2) / zoom + dx)
            if 0 <= xa < l:
                xs.append(a[ya * l + xa])
                ys.append(b[y * l + x])
    n = len(xs)
    if n < 200:
        return -1
    mx, my = sum(xs) / n, sum(ys) / n
    vx, vy = sum((p - mx) ** 2 for p in xs), sum((q - my) ** 2 for q in ys)
    return sum((p - mx) * (q - my) for p, q in zip(xs, ys)) / (math.sqrt(vx * vy) or 1)


def sauts_de_vue(gris):
    """Sauts de vue de la caméra : [(première seconde, dernière seconde, nature)], nature = "avant"
    (zoom x2), "arriere" (zoom x0,5) ou "autre" (changement de vue sans zoom, ou saut au bord)."""
    n = len(gris)
    diff = [sum(abs(p - q) for p, q in zip(gris[i], gris[i + 1])) / len(gris[i]) for i in range(n - 1)]
    sauts, t = [], 0
    while t < n - 1:
        if diff[t] <= SAUT:
            t += 1
            continue
        fin = t
        while fin + 1 < n - 1 and diff[fin + 1] > SAUT:
            fin += 1
        for _ in range(2):                  # le saut commence et finit plus doucement : 2 s de marge
            if t >= 1 and diff[t - 1] > SAUT / 2:
                t -= 1
            if fin + 1 < n - 1 and diff[fin + 1] > SAUT / 2:
                fin += 1
        nature = "autre"
        if t >= 1 and fin + 2 < n:          # vue stable juste avant et juste après le saut
            a, b = gris[t - 1], gris[fin + 2]
            decalages = [(dx, dy) for dx in (-12, -6, 0, 6, 12) for dy in (-12, -6, 0, 6, 12)]
            meme = max(_ressemblance(a, b, 1, dx, dy) for dx, dy in decalages)
            avant = max(_ressemblance(a, b, 2, dx, dy) for dx, dy in decalages)
            arriere = max(_ressemblance(b, a, 2, dx, dy) for dx, dy in decalages)
            # seuils réglés sur des tours par beau temps et par temps gris et brumeux (peu de relief)
            if max(avant, arriere) >= 0.75 and max(avant, arriere) > meme + 0.07 and abs(avant - arriere) >= 0.03:
                nature = "avant" if avant > arriere else "arriere"
        sauts.append((t, fin + 1, nature))
        t = fin + 2
    return sauts


def passage_zoome(gris):
    """(première, dernière seconde) du plus long passage zoomé sur les rouleaux, sinon None :
    d'un zoom avant jusqu'au saut suivant (ZOOM_MAX s au plus), ou les ZOOM_AVANT s qui précèdent
    un zoom arrière (depuis le saut précédent)."""
    n, sauts, passages = len(gris), sauts_de_vue(gris), []
    for i, (debut, fin, nature) in enumerate(sauts):
        if nature == "avant":
            suivant = sauts[i + 1][0] if i + 1 < len(sauts) else n
            passages.append((fin + 1, min(suivant, fin + 1 + ZOOM_MAX) - 1))
        elif nature == "arriere" and not (i and sauts[i - 1][2] == "avant"):
            precedent = sauts[i - 1][1] + 1 if i else 0
            passages.append((max(precedent, debut - ZOOM_AVANT), debut - 1))
    passages = [p for p in passages if p[1] - p[0] + 1 >= SERRE_DUREE]
    return max(passages, key=lambda p: p[1] - p[0], default=None)


def face_a_la_mer(f, bandes=8):
    """Vignette RVB face à la mer : dans chacune des `bandes` verticales, du sable tout en bas
    (rouge nettement au-dessus du bleu, même par temps gris), de l'eau ou de l'écume sur les
    10 lignes au-dessus, et le rivage à la même hauteur partout (à 3/36 près), donc horizontal.
    Écarte les vues obliques sur la plage, les dunes, la forêt et la nuit."""
    l, h = COULEUR
    lb, rivages = l // bandes, []
    for k in range(bandes):
        chaud = []                          # rouge - bleu moyen de chaque ligne de la bande
        for y in range(h):
            t = 0
            for x in range(k * lb, (k + 1) * lb):
                i = (y * l + x) * 3
                t += f[i] - f[i + 2]
            chaud.append(t / lb)
        y = h - 1
        while y >= 0 and chaud[y] > 20:     # sable
            y -= 1
        if y == h - 1 or y < 10 or sum(c < 12 for c in chaud[y - 9:y + 1]) < 9:
            return False
        rivages.append(y)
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


def capture_tour(cam, sortie, deja, attente=0):
    """Caméra mobile : on prend tout le direct disponible (~2 min), vidéo de DUREE_VIDEO autour de
    la vue serrée (zoom) sur les rouleaux au nord si elle y est, une image au milieu de la vue face
    à la mer si elle y est. attente (s) : tant que le zoom n'y est pas, on relit le direct (lectures
    qui se recouvrent de RECOUVREMENT s) ; une attente vaine laisse ID_..._attente.txt dans sortie.
    Même retour que capture()."""
    depart, limite = time.monotonic(), time.monotonic() + attente
    video, image, heures, duree = sortie / "en_cours_zoom.mp4", sortie / "en_cours_mer.jpg", {}, 0
    try:
        while True:
            lecture = time.monotonic()
            tour, debut, taille = telecharger(cam, sortie, duree=None)
            try:
                gris = _vignettes(tour, VIGNETTE)
                n = len(gris)
                serre = passage_zoome(gris)
                if serre:                   # centrée sur le passage zoomé, début sur une image clé (2 s)
                    duree = min(DUREE_VIDEO, n)
                    t = int(min(max(0, (serre[0] + serre[1] + 1) / 2 - duree / 2), n - duree)) // 2 * 2
                    subprocess.run([_ffmpeg(), "-v", "error", "-y", "-ss", str(t), "-i", str(tour), "-t",
                                    str(duree), "-c", "copy", "-movflags", "+faststart", str(video)], check=True)
                    heures["video"] = debut + timedelta(seconds=serre[0])
                if "image" not in heures:   # une image, au milieu de la vue face à la mer
                    mer = plus_longue([face_a_la_mer(f) for f in _vignettes(tour, COULEUR, True)], MER_DUREE)
                    if mer:
                        subprocess.run([_ffmpeg(), "-v", "error", "-y", "-ss", f"{(mer[0] + mer[1] + 1) / 2:.1f}",
                                        "-i", str(tour), "-frames:v", "1", "-q:v", "2", str(image)], check=True)
                        heures["image"] = debut + timedelta(seconds=mer[0])
            finally:
                tour.unlink()
            pause = max(20, n - RECOUVREMENT - (time.monotonic() - lecture))
            if serre or time.monotonic() + pause >= limite:
                break
            time.sleep(pause)
        if attente:
            attendu = f"{time.monotonic() - depart:.0f} s d'attente"
            print(f"{cam['id']} : zoom {'trouvé après' if serre else 'introuvable en'} {attendu}")
            if not serre:
                local = datetime.now(timezone.utc).astimezone(PARIS)
                (sortie / f"{cam['id']}_{local:%Y-%m-%d_%Hh%M}_attente.txt").write_text(attendu + "\n")
        if not heures:
            raise PasLeBonMoment("ni zoom sur les rouleaux ni vue face à la mer "
                                 + (f"en {attendu}" if attente else f"dans les {n} s du direct"))
        heure = min(heures.values()).astimezone(PARIS)
        nom = f"{cam['id']}_{heure:%Y-%m-%d_%Hh%M}"
        if f"{nom}.mp4" in deja or f"{nom}_1.jpg" in deja:
            raise DejaEnvoye(f"capture de {heure:%Hh%M} déjà envoyée")
        fichiers = []
        if "video" in heures:
            fichiers.append(video.replace(sortie / f"{nom}.mp4"))
            DUREES[fichiers[0].name] = duree
        if "image" in heures:
            fichiers.append(image.replace(sortie / f"{nom}_1.jpg"))
        return fichiers, heure, heure, taille
    finally:
        for f in (video, image):            # rien d'inachevé dans sortie (tout y part dans la release)
            if f.exists():
                f.unlink()


def minutes_consommees(local):
    """Minutes GitHub Actions consommées ce mois par le dépôt (chaque lancement arrondi à la minute
    supérieure) ; None hors GitHub Actions ou si l'API ne répond pas."""
    depot, total = os.environ.get("GITHUB_REPOSITORY"), 0
    if not depot:
        return None
    dernier = ((local.replace(day=28) + timedelta(days=4)).replace(day=1) - timedelta(days=1)).day
    # l'API ne rend que 1 000 lancements par filtre : trois tranches (jamais un jour qui n'existe pas,
    # comme le 31 novembre : l'API ne renverrait rien)
    for a, b in ((1, 10), (11, 20), (21, dernier)):
        r = subprocess.run(["gh", "api", "--paginate", "-q", r'.workflow_runs[] | "\(.run_started_at) \(.updated_at)"',
                            f"repos/{depot}/actions/runs?per_page=100&created={local:%Y-%m}-{a:02d}..{local:%Y-%m}-{b:02d}"],
                           capture_output=True, text=True)
        if r.returncode:
            return None
        for ligne in r.stdout.splitlines():
            debut, fin = (datetime.fromisoformat(x.replace("Z", "+00:00")) for x in ligne.split())
            total += max(1, math.ceil((fin - debut).total_seconds() / 60))
    return total


def attente_zoom(cam, local, deja):
    """Attente (s) du zoom permise à ce lancement : aucune vidéo de la caméra depuis 3 h, pas
    d'attente vaine depuis 1 h, moins de ESSAIS attentes vaines aujourd'hui, et assez de minutes
    GitHub Actions pour finir le mois (consommées + lancements à venir + attente <= QUOTA - RESERVE)."""
    noms = [d for d in deja if d.startswith(cam["id"] + "_")]
    essais = [heure_du_nom(d) for d in noms if d.endswith("_attente.txt") and f"_{local:%Y-%m-%d}_" in d]
    videos = [heure_du_nom(d) for d in noms if d.endswith(".mp4")]
    if len(essais) >= ESSAIS or any(h and local - h < timedelta(hours=1) for h in essais):
        return 0
    if any(h and timedelta(0) <= local - h < timedelta(hours=3) for h in videos):
        return 0
    h1, h2, attente = HORAIRES.get(local.month, HORAIRES[0])
    consommees = minutes_consommees(local) if attente and QUOTA else None
    if consommees is not None:
        fin_du_mois = (local.replace(day=28) + timedelta(days=4)).replace(day=1) - timedelta(days=1)
        a_venir = (fin_du_mois.day - local.day) * ((h2 - h1 + 1) * 4 * MINUTES + 1)
        if consommees + a_venir + attente / 60 > QUOTA - RESERVE:
            print(f"{cam['id']} : pas d'attente du zoom, quota trop juste ({consommees} min consommées ce "
                  f"mois + {a_venir:.0f} à venir)")
            return 0
    elif attente and QUOTA and os.environ.get("GITHUB_REPOSITORY"):
        return 0                            # consommation inconnue : prudence
    return attente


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
        attente = attente_zoom(cam, local, deja) if cam["tour"] and not force else 0
        (fichiers, heure, diffusion, taille), etat = capture(cam, sortie, deja, attente=attente), "ok"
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
            recents = [heure_du_nom(d) for d in deja if d.startswith(cam["id"] + "_")
                       and d.endswith((".mp4", ".jpg"))]
            premiere = not any(h and timedelta(0) <= local - h < timedelta(hours=3) for h in recents)
        envoi = fichiers
        if cam["cadrage"]:
            video, taille = video_telephone(cam, fichiers[0], taille)
            envoi = [video] + fichiers[1:]
        texte_album = legende(cam, heure, mr, mt, diffusion)
        etat += ", " + envoyer_album(envoi, texte_album, not premiere, taille)
        etat += ", avec son" if premiere else ", silencieux"
    ligne = f"{cam['id']}  {texte}  {etat}  {json.dumps([f.name for f in fichiers], ensure_ascii=False)}"
    return ligne, envoye, "ÉCHEC" in etat


def muet(cams, local, deja):
    """Bilan du soir : une caméra sans condition de vagues qui n'a rien envoyé aujourd'hui alors
    que MUET lancements au moins étaient favorables (jour + marée) déclenche une alerte Telegram,
    une seule fois (tag muet-ID du dépôt), puis un message quand les captures reprennent."""
    depot = os.environ.get("GITHUB_REPOSITORY")
    for cam in cams:
        if cam["houle_min"] is not None:    # sans vagues, ne rien envoyer est normal
            continue
        debut = local.replace(hour=HORAIRES.get(local.month, HORAIRES[0])[0], minute=0, second=0, microsecond=0)
        heures = [debut + i * INTERVALLE for i in range(60) if debut + i * INTERVALLE <= local]
        bons = sum(conditions(cam, h, houle=False)[0] for h in heures)
        recu = any(n.startswith(f"{cam['id']}_{local:%Y-%m-%d}") and n.endswith((".mp4", ".jpg"))
                   for n in deja)
        tag = f"repos/{depot}/git/refs/tags/muet-{cam['id']}"
        signale = bool(depot) and subprocess.run(["gh", "api", tag.replace("/refs/", "/ref/")],
                                                 capture_output=True).returncode == 0
        etat = "rien à signaler"
        if recu and signale:
            subprocess.run(["gh", "api", "-X", "DELETE", tag], capture_output=True)
            etat = "reprise, " + telegram("sendMessage", {"text": f"✅ {cam['nom']} : les captures ont repris."})
        elif not recu and bons >= MUET and not signale:
            if depot:
                subprocess.run(["gh", "api", "-X", "POST", f"repos/{depot}/git/refs", "-f",
                                f"ref=refs/tags/muet-{cam['id']}", "-f", f"sha={os.environ['GITHUB_SHA']}"],
                               capture_output=True)
            etat = "ALERTE, " + telegram("sendMessage", {"text": (
                f"⚠️ {cam['nom']} : aucune capture aujourd'hui alors que la marée était bonne pendant "
                f"{bons * 15 // 60} h de jour. La reconnaissance des vues est peut-être à régler. "
                f"Pas d'autre message tant que ça ne repart pas.")})
        print(f"{local:%Y-%m-%d %H:%M}  {cam['id']}  {bons} lancements favorables, "
              f"{'capture reçue' if recu else 'aucune capture'}"
              f"{', déjà signalée' if signale else ''}  -> {etat}")


def tags(prefixe):
    """Noms des tags du dépôt qui commencent par prefixe ; None hors GitHub Actions ou en cas d'erreur."""
    depot = os.environ.get("GITHUB_REPOSITORY")
    if not depot:
        return None
    r = subprocess.run(["gh", "api", f"repos/{depot}/git/matching-refs/tags/{prefixe}", "-q", ".[].ref"],
                       capture_output=True, text=True)
    return {l.split("/tags/", 1)[1] for l in r.stdout.split()} if r.returncode == 0 else None


def dernier_clip(cam):
    """Début (UTC) du dernier segment vidéo en ligne de la caméra, None si aucun n'est daté."""
    source, dates = source_du_flux(cam), []
    for hote in HOTES:
        try:
            url = FLUX.format(hote=hote, source=source)
            variantes = [l for l in _get(url).splitlines() if l and not l.startswith("#")]
            playlist = _get(url.rsplit("/", 1)[0] + "/" + variantes[0])
            for date in re.findall(r"#EXT-X-PROGRAM-DATE-TIME:(\S+)", playlist)[-1:]:
                dates.append(datetime.fromisoformat(date.replace("Z", "+00:00").replace("+0000", "+00:00")))
        except Exception:
            pass
    return max(dates, default=None)


def etat_cameras(cams):
    """Une caméra sans nouveau clip depuis COUPURE est signalée une fois (tag coupee-ID), puis un
    message part dès qu'elle rediffuse, quelle que soit la marée."""
    depot, coupees = os.environ.get("GITHUB_REPOSITORY"), tags("coupee-")
    if coupees is None:
        return
    for cam in cams:
        try:
            fin = dernier_clip(cam)
        except Exception:
            fin = None
        if fin is None:
            continue
        age, tag, vu = datetime.now(timezone.utc) - fin, f"coupee-{cam['id']}", fin.astimezone(PARIS)
        if age > COUPURE and tag not in coupees:
            r = subprocess.run(["gh", "api", "-X", "POST", f"repos/{depot}/git/refs", "-f",
                                f"ref=refs/tags/{tag}", "-f", f"sha={os.environ['GITHUB_SHA']}"],
                               capture_output=True)
            if r.returncode == 0:
                etat = telegram("sendMessage", {"disable_notification": "true", "text": (
                    f"⚠️ {cam['nom']} : la caméra ne diffuse plus depuis le {JOURS[vu.weekday()]} "
                    f"{vu:%d/%m à %Hh%M}. Un message arrivera dès qu'elle rediffusera.")})
                print(f"{cam['id']}  caméra coupée depuis {vu:%d/%m %Hh%M}, {etat}")
        elif age < FRAICHEUR and tag in coupees:
            subprocess.run(["gh", "api", "-X", "DELETE", f"repos/{depot}/git/refs/tags/{tag}"],
                           capture_output=True)
            suite = "à la prochaine bonne marée" + (" avec assez de vagues" if cam["houle_min"] else "")
            etat = telegram("sendMessage", {"text": (
                f"✅ {cam['nom']} : la caméra rediffuse (depuis {vu:%Hh%M} au plus tard). "
                f"Les captures reprendront {suite}.")})
            print(f"{cam['id']}  caméra de retour, {etat}")


def _hm(minutes):
    return f"{int(minutes // 60)}h{int(minutes % 60):02d}"


def creneaux(cam, jour):
    """Créneaux de capture du jour (datetime à midi, heure légale) : [(début, fin, pleine mer ou
    None, coefficient ou None)], en minutes depuis minuit ; pleine mer = (minutes, hauteur)."""
    serie = serie_maree(cam, jour.date())
    lever, coucher = soleil(jour.date(), cam["lieu"])
    h1, h2, _ = HORAIRES.get(jour.month, HORAIRES[0])
    bornes = []
    for h in (lever - MARGE, coucher + MARGE):
        h = h.astimezone(PARIS)
        bornes.append(h.hour * 60 + h.minute)
    a, b = max(bornes[0], h1 * 60), min(bornes[1], h2 * 60 + 45)
    pleines = pleines_mers(serie)
    resultat, debut, fin = [], None, None
    for m, v in serie + [(10 ** 6, 0)]:
        if a <= m <= b and (cam["hauteur_min"] is None or v >= cam["hauteur_min"]):
            debut, fin = (m if debut is None else debut), m
        elif debut is not None:
            pm = min(pleines, key=lambda p: abs(p[0] - (debut + fin) / 2), default=None)
            if pm and not debut - 240 <= pm[0] <= fin + 240:
                pm = None
            resultat.append((debut, fin, pm, None))
            debut = None
    return resultat


def resume(cams, local):
    """Message du soir : créneaux de capture du lendemain (jour + marée) par caméra, avec la pleine
    mer, le coefficient et les vagues prévues."""
    demain = (local + timedelta(days=1)).replace(hour=12, minute=0, second=0, microsecond=0)
    coupees = tags("coupee-") or set()
    lignes = [f"🗓 Demain {JOURS[demain.weekday()]} {demain:%d/%m}"]
    for cam in cams:
        lignes.append("")
        lignes.append(f"📍 {cam['nom']}" + (" (caméra coupée)" if f"coupee-{cam['id']}" in coupees else ""))
        try:
            liste = creneaux(cam, demain)
        except Exception as e:
            lignes.append(f"marée inconnue ({e})")
            continue
        vagues = {}
        try:
            p = json.loads(_get(PREVISION.format(*cam["mer"])))["hourly"]
            vagues = dict(zip(p["time"], p["wave_height"]))
        except Exception:
            pass
        if cam["hauteur_min"] is None:     # toute marée : la journée, puis chaque pleine mer
            lever, coucher = soleil(demain.date(), cam["lieu"])
            lever, coucher = (lever - MARGE).astimezone(PARIS), (coucher + MARGE).astimezone(PARIS)
            lignes.append(f"☀️ Captures de {lever:%Hh%M} à {coucher:%Hh%M}")
            a, b = lever.hour * 60 + lever.minute - 120, coucher.hour * 60 + coucher.minute + 120
            liste = [(pm[0], pm[0], pm, None) for pm in pleines_mers(serie_maree(cam, demain.date()))
                     if a <= pm[0] <= b]
        if not liste:
            lignes.append("aucun créneau (marée trop basse de jour)")
        for debut, fin, pm, coef in liste:
            ligne = f"🌊 {_hm(debut)} à {_hm(fin)}" if cam["hauteur_min"] is not None else "🌊"
            if pm:
                ligne += (" · " if cam["hauteur_min"] is not None else " ") + f"PM ≈ {_hm(pm[0])} ({_num(pm[1], 1)} m)"
            v = vagues.get(f"{demain:%Y-%m-%d}T{int((debut + fin) / 2 // 60):02d}:00")
            if v is not None:
                ligne += f" · vagues {_num(v)} m"
                if cam["houle_min"] is not None:
                    ligne += " ✅" if v >= cam["houle_min"] else f" ❌ (< {_num(cam['houle_min'])} m)"
            lignes.append(ligne)
    texte = "\n".join(lignes)
    print(texte)
    print(telegram("sendMessage", {"text": texte, "disable_notification": "true"}))


def main():
    """--verifier n'écrit que capturer=true/false (dans $GITHUB_OUTPUT sous GitHub Actions),
    pour n'installer ffmpeg que si une capture est nécessaire."""
    arg = sys.argv
    sortie = Path(arg[arg.index("--sortie") + 1]) if "--sortie" in arg else Path("sortie")
    if "--timelapse" in arg:
        return timelapse(Path(arg[arg.index("--timelapse") + 1]), sortie)
    force = "--force" in arg
    cams = [c for c in WEBCAMS if "--webcam" not in arg or c["id"] == arg[arg.index("--webcam") + 1]]
    local = datetime.now(timezone.utc).astimezone(PARIS)
    if "--muet" in arg:
        return muet(cams, local, os.environ.get("DEJA_ENVOYES", "").split())
    if "--resume" in arg:
        return resume(cams, local)
    if "--verifier" in arg:
        try:
            etat_cameras(cams)
        except Exception as e:              # ne doit jamais empêcher une capture
            print(f"état des caméras : {e}")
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

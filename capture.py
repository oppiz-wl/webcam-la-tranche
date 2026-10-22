"""Captures de la webcam Viewsurf « La Tranche-sur-Mer - Embarcadère » (ffmpeg + Python pur).

  python capture.py [--sortie DOSSIER] [--force]

Lancé toutes les 15 min par GitHub Actions (.github/workflows/capture.yml), ou à la main.
Conditions : il fait jour (lever - 30 min à coucher + 30 min) ET la hauteur d'eau SHOM à
L'Aiguillon-sur-Mer (port de référence le plus proche) est d'au moins HAUTEUR_MIN.
--force ignore les deux conditions (test).

La playlist HLS garde les ~144 dernières secondes du direct : on télécharge les derniers segments
(12 s chacun) au lieu d'attendre, on les assemble en une vidéo d'une minute (MP4 fragmenté, sans
réencodage) et ffmpeg en extrait NB_IMAGES images espacées de ECART secondes.

Sortie : DOSSIER/AAAA-MM-JJ_HHhMM.mp4 et AAAA-MM-JJ_HHhMM_1..5.jpg (heure du lancement ; l'heure
exacte est incrustée sur l'image), une ligne de journal par lancement dans DOSSIER/capture.log.
"""
import json, math, os, re, shutil, subprocess, sys, time, urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

PAGE = "https://pv.viewsurf.com/2094/La-Tranche-sur-mer-Embarcadere"
FLUX = "https://ds2-cache.quanteec.com/contents/encodings/live/{source}/master.m3u8"
MAREE = ("https://services.data.shom.fr/b2q8lrcdl4s04cbabsj4nhcb/hdm/spm/wl?harborName={port}"
         "&duration=1&date={jour}&utc=standard&nbWaterLevels=288")   # heure légale, pas de 5 min
PORT_MAREE = "AIGUILLON_SUR_MER"
HAUTEUR_MIN = 4.20                  # m au-dessus du zéro des cartes
DUREE_VIDEO = 60                    # s
NB_IMAGES, ECART = 5, 10            # 5 images espacées de 10 s
LAT, LON = 46.345, -1.433           # La Tranche-sur-Mer, pour le lever/coucher du soleil
MARGE = timedelta(minutes=30)
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)", "Referer": "https://maree.shom.fr/"}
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


def soleil(jour):
    """(lever, coucher) en UTC pour LAT/LON, formule NOAA simplifiée (précision ~2 min)."""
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


def hauteur_eau(local):
    """Hauteur d'eau prédite (m) à l'heure légale `local`, interpolée entre deux points SHOM."""
    jour = f"{local:%Y-%m-%d}"
    points = json.loads(_get(MAREE.format(port=PORT_MAREE, jour=jour)))[jour]
    minutes = local.hour * 60 + local.minute + local.second / 60
    serie = [(int(h[:2]) * 60 + int(h[3:5]), v) for h, v in points]
    for (m1, v1), (m2, v2) in zip(serie, serie[1:]):
        if m1 <= minutes <= m2:
            return v1 + (v2 - v1) * (minutes - m1) / (m2 - m1)
    return serie[-1][1]


def source_du_flux():
    """Identifiant du flux lu dans la page (il peut changer, on le relit à chaque fois)."""
    m = re.search(r'"source":\s*"([^"]+)"', _get(PAGE))
    if not m:
        raise RuntimeError("identifiant du flux introuvable dans la page")
    return m.group(1)


def derniers_segments(master_url, duree):
    """URL de l'init et des derniers segments couvrant `duree` s. Juste après un redémarrage du
    flux la playlist est courte : on attend qu'elle se remplisse (2 min au plus)."""
    master = _get(master_url)
    variante = [l for l in master.splitlines() if l and not l.startswith("#")][0]
    base = master_url.rsplit("/", 1)[0] + "/"
    for _ in range(12):
        playlist = _get(base + variante)
        segs, longueur = [], 0
        for l in playlist.splitlines():
            if l.startswith("#EXTINF:"):
                longueur = float(l[8:].split(",")[0])
            elif l and not l.startswith("#"):
                segs.append((base + l, longueur))
        choisis, total = [], 0
        for url, lg in reversed(segs):
            choisis.insert(0, url)
            total += lg
            if total >= duree - 0.5:
                init = re.search(r'#EXT-X-MAP:URI="([^"]+)"', playlist).group(1)
                return base + init, choisis
        time.sleep(12)
    raise RuntimeError(f"seulement {total:.0f} s disponibles dans la playlist")


def capture(sortie, nom):
    init, segs = derniers_segments(FLUX.format(source=source_du_flux()), DUREE_VIDEO)
    brut, video = sortie / f"{nom}_brut.mp4", sortie / f"{nom}.mp4"
    with open(brut, "wb") as f:             # init + fragments = MP4 fragmenté
        f.write(_get(init, True))
        for url in segs:
            f.write(_get(url, True))
    # copie sans réencodage : remet le temps à zéro (le brut garde l'horloge du direct)
    subprocess.run([_ffmpeg(), "-v", "error", "-y", "-i", str(brut), "-c", "copy",
                    "-movflags", "+faststart", str(video)], check=True)
    brut.unlink()
    fichiers = [video]
    for i in range(NB_IMAGES):
        image = sortie / f"{nom}_{i + 1}.jpg"
        subprocess.run([_ffmpeg(), "-v", "error", "-y", "-ss", str(i * ECART), "-i", str(video),
                        "-frames:v", "1", "-q:v", "2", str(image)], check=True)
        fichiers.append(image)
    return fichiers


def conditions(local):
    """(capturer ?, description de la marée)."""
    maintenant = local.astimezone(timezone.utc)
    lever, coucher = soleil(local.date())
    if not (lever - MARGE <= maintenant <= coucher + MARGE):
        return False, "nuit"
    try:
        hauteur = hauteur_eau(local)
    except Exception as e:                  # SHOM indisponible : on capture quand même
        return True, f"marée inconnue ({e})"
    if hauteur < HAUTEUR_MIN:
        return False, f"marée {hauteur:.2f} m < {HAUTEUR_MIN:.2f} m"
    return True, f"marée {hauteur:.2f} m"


def main():
    """--verifier : n'écrit que capturer=true/false (dans $GITHUB_OUTPUT sous GitHub Actions),
    pour n'installer ffmpeg que si une capture est nécessaire."""
    sortie = Path(sys.argv[sys.argv.index("--sortie") + 1]) if "--sortie" in sys.argv else Path("sortie")
    local = datetime.now(timezone.utc).astimezone(PARIS)
    ok, maree = conditions(local)
    ok = ok or "--force" in sys.argv
    if "--verifier" in sys.argv or not ok:
        print(f"{local:%Y-%m-%d %H:%M}  {maree}  -> {'capture' if ok else 'rien à faire'}")
        if "GITHUB_OUTPUT" in os.environ:
            with open(os.environ["GITHUB_OUTPUT"], "a") as f:
                f.write(f"capturer={'true' if ok else 'false'}\n")
        return
    sortie.mkdir(parents=True, exist_ok=True)
    try:
        fichiers, etat = capture(sortie, f"{local:%Y-%m-%d_%Hh%M}"), "ok"
    except Exception as e:
        fichiers, etat = [], f"ÉCHEC ({e})"
    ligne = (f"{local:%Y-%m-%d %H:%M:%S}  {maree}  {etat}  "
             f"{json.dumps([f.name for f in fichiers], ensure_ascii=False)}")
    print(ligne)
    with open(sortie / "capture.log", "a", encoding="utf-8") as log:
        log.write(ligne + "\n")
    if not fichiers:
        sys.exit(1)


if __name__ == "__main__":
    main()

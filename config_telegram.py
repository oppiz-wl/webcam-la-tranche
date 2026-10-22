"""Configuration du bot Telegram, à lancer une fois soi-même :  python config_telegram.py

Demande le jeton donné par @BotFather (saisie masquée), attend un message envoyé au bot pour
connaître la conversation, puis enregistre TELEGRAM_TOKEN et TELEGRAM_CHAT dans les secrets du
dépôt GitHub (gh doit être connecté) et envoie un message de test.
"""
import getpass, json, subprocess, sys, time, urllib.parse, urllib.request

DEPOT = "oppiz-wl/webcam-la-tranche"


def api(jeton, methode, **params):
    url = f"https://api.telegram.org/bot{jeton}/{methode}"
    data = urllib.parse.urlencode(params).encode() if params else None
    with urllib.request.urlopen(url, data=data, timeout=40) as r:
        return json.load(r)["result"]


def main():
    jeton = getpass.getpass("Jeton du bot (donné par @BotFather, la saisie ne s'affiche pas) : ").strip()
    try:
        bot = api(jeton, "getMe")
    except Exception as e:
        sys.exit(f"Jeton refusé par Telegram ({e}).")
    print(f"Bot trouvé : @{bot['username']}. Dans Telegram, ouvrez-le et envoyez-lui « /start ».")
    chat, debut = None, time.time()
    while chat is None and time.time() - debut < 300:
        for maj in api(jeton, "getUpdates", timeout=25):
            message = maj.get("message") or {}
            if message.get("chat", {}).get("type") == "private":
                chat = message["chat"]["id"]
    if chat is None:
        sys.exit("Aucun message reçu en 5 min, relancez le script.")
    for nom, valeur in (("TELEGRAM_TOKEN", jeton), ("TELEGRAM_CHAT", str(chat))):
        subprocess.run(["gh", "secret", "set", nom, "-R", DEPOT], input=valeur, text=True, check=True)
    api(jeton, "sendMessage", chat_id=chat,
        text="✅ Bot configuré : les captures de la webcam de La Tranche arriveront ici.")
    print("Secrets enregistrés dans GitHub et message de test envoyé.")


if __name__ == "__main__":
    main()

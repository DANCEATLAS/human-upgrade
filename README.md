# Human Upgrade reader

A small personal project. **It is not part of Dance Atlas and shares nothing with it**: its own code, its own
key, its own files. Nothing in this repository is read or used by any other project.

What it does: once a day a GitHub Actions job reads full transcripts of the podcast "The Human Upgrade" with a
free model (Gemini free tier, flash-lite only) and notes every single thing a person takes, does, uses or avoids,
with who said it and how. No transcript is stored. Each episode's notes are saved **encrypted** under `data/`;
only the owner's assistant can open them. `state.json` says which episodes were read; `modalities.json` holds
generic names only.

Files: `extract.py` (the reader), `episodes.json` (where each episode's transcript is),
`.github/workflows/human_upgrade.yml` (the daily job).

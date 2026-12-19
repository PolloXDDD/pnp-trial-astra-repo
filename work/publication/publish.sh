#!/bin/bash
# Publish the explicitly reviewed staged changes, then check the remote ref.
set -eu
cd "$(git rev-parse --show-toplevel)"
python3 work/publication/check_links.py
python3 work/publication/verify_archive.py --write
git add -f MANIFEST.tsv
git commit -qm "$1"
git push origin main
local_commit=$(git rev-parse HEAD)
remote_commit=$(git ls-remote origin refs/heads/main | cut -f1)
test "$local_commit" = "$remote_commit"
echo "Verified main at $remote_commit"
git status -sb

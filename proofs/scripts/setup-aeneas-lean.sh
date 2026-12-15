#!/bin/sh
# Clone or link Aeneas (Lean backend) at the pinned commit into proofs/.tools/aeneas.
set -eu
cd "$(dirname "$0")/.."
rev=2e3d4488280bb8a95411db81019a7854a784861f
mkdir -p .tools
if [ -L .tools/aeneas ] || [ -d .tools/aeneas/.git ]; then
  exit 0
fi
git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
cd .tools/aeneas
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"

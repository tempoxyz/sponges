#!/bin/sh
# Clone or link shina-lab/sail-x86 at the pinned commit into proofs/.tools/sail-x86.
set -eu
cd "$(dirname "$0")/.."
rev=518a8d48c2e6b5d776c0c260022957a08e38ae05
mkdir -p .tools
if [ -L .tools/sail-x86 ] || [ -d .tools/sail-x86/.git ]; then
  exit 0
fi
git clone --quiet https://github.com/shina-lab/sail-x86.git .tools/sail-x86
cd .tools/sail-x86
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"

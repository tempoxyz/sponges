#!/bin/sh
# Clone or link VCVio at the pinned commit into proofs/.tools/VCVio.
set -eu
cd "$(dirname "$0")/.."
rev=6924b5e880b4802677493ce9467a57871ff9d6fc
mkdir -p .tools
if [ -L .tools/VCVio ] || [ -d .tools/VCVio/.git ]; then
  exit 0
fi
git clone --quiet https://github.com/Verified-zkEVM/VCVio.git .tools/VCVio
cd .tools/VCVio
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"

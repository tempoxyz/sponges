#!/bin/sh
# Clone or link Janus (x86-64 ISA semantics) at the pinned commit into proofs/.tools/Janus.
set -eu
cd "$(dirname "$0")/.."
rev=119fcccaf1e89c5599a0507948c2ff8a45bd4e47
mkdir -p .tools
if [ -L .tools/Janus ] || [ -d .tools/Janus/.git ]; then
  exit 0
fi
git clone --quiet https://github.com/Giulio2002/Janus.git .tools/Janus
cd .tools/Janus
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"

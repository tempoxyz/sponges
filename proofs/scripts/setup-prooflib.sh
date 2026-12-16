#!/bin/sh
# Clone or link google-deepmind/code-verification (AArch64 semantics / ProofLib)
# at the pinned commit into proofs/.tools/code-verification.
set -eu
cd "$(dirname "$0")/.."
rev=8c8d371f1962ac73435c8eb148678991f5c3470d
mkdir -p .tools
if [ -L .tools/code-verification ] || [ -d .tools/code-verification/.git ]; then
  exit 0
fi
git clone --quiet https://github.com/google-deepmind/code-verification.git .tools/code-verification
cd .tools/code-verification
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"

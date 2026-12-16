#!/usr/bin/env bash
# Build the standalone keccak-driver crate against this repository's keccak crate.
# Note: bin/keccak-driver.elf (sha256: 8a20c03b3bef14a3771af25a5ef400051e352426fc2fc6cac4f4fffb223b7494)
# is the pinned AArch64 reference ELF proved by KeccakBin/Code.lean (slhdsa::shake256::permute)
# and is not overwritten by this script.
set -euo pipefail
cd "$(dirname "$0")"
export CARGO_BUILD_JOBS=1
export CARGO_NET_GIT_FETCH_WITH_CLI=true
target="${1:-}"
(
  cd driver
  if [ -n "$target" ]; then
    cargo build --release --locked --target "$target"
  else
    cargo build --release --locked
  fi
)
pinned=8a20c03b3bef14a3771af25a5ef400051e352426fc2fc6cac4f4fffb223b7494
actual_pinned=$(sha256sum bin/keccak-driver.elf | awk '{print $1}')
if [ "$actual_pinned" != "$pinned" ]; then
  echo "pinned bin/keccak-driver.elf hash mismatch: expected $pinned, got $actual_pinned" >&2
  exit 1
fi
echo "OK: driver built cleanly; pinned bin/keccak-driver.elf verified ($actual_pinned)"

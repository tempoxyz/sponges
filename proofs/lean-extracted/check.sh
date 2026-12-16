#!/bin/sh
# Setup patched Aeneas Lean stdlib (if needed), build KeccakExtracted, scan for
# forbidden tokens, and axiom-audit Audit.lean.
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

if [ ! -f ../.tools/aeneas/backends/lean/Aeneas/Std/Mono.lean ]    || [ ! -d ../.tools/aeneas/backends/lean/Aeneas/Std/CoreArch ]; then
  sh ../scripts/setup-aeneas-lean.sh
fi

lake build

if grep -rnwE "sorry|admit|native_decide|bv_decide" KeccakExtracted KeccakExtracted.lean    || grep -rnE "^[[:space:]]*(private[[:space:]]+)?(axiom|opaque) " KeccakExtracted KeccakExtracted.lean; then
  echo "FAIL: forbidden token found in proofs/lean-extracted"
  exit 1
fi

out=$(lake env lean Audit.lean 2>&1) || {
  echo "$out"
  echo "FAIL: proofs/lean-extracted/Audit.lean failed to elaborate"
  exit 1
}
n=$(grep -c "^#print axioms" Audit.lean)
joined=$(printf '%s\n' "$out" | tr '\n' ' ' | sed 's/  */ /g')
dep_lists=$(printf '%s\n' "$joined" | grep -o "depends on axioms: \[[^]]*\]" || true)
n_dep=$(printf '%s\n' "$dep_lists" | grep -c "depends on axioms:" || true)
n_none=$(printf '%s\n' "$joined" | grep -o "does not depend on any axioms" | wc -l | tr -d ' ')
seen=$((n_dep + n_none))
bad=$(printf '%s\n' "$dep_lists" | sed 's/.*\[//; s/\]//' | tr ',' '\n'   | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' | grep -v '^$'   | grep -vxE "propext|Classical\.choice|Quot\.sound" || true)
if [ "$seen" != "$n" ] || [ -n "$bad" ]; then
  echo "$out"
  echo "FAIL: proofs/lean-extracted axiom audit failed ($seen/$n reported; disallowed axioms: $bad)"
  exit 1
fi
echo "PASS: proofs/lean-extracted ($n theorems audited; only propext, Classical.choice, Quot.sound)"

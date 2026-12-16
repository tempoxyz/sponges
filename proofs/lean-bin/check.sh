#!/bin/sh
# lean-bin checks: build, forbidden tokens, and the axioms of every checked theorem.
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lake build
if grep -rnwE "sorry|admit|native_decide|bv_decide" KeccakBin KeccakBin.lean    || grep -rnE "^[[:space:]]*(private[[:space:]]+)?(axiom|opaque) " KeccakBin KeccakBin.lean; then
  echo "FOUND sorry/admit/axiom/opaque/native_decide/bv_decide"; exit 1
fi
out=$(lake env lean Audit.lean 2>&1) || { echo "$out"; echo "Audit.lean failed to elaborate"; exit 1; }
n=$(grep -c "^#print axioms" Audit.lean)
joined=$(printf '%s\n' "$out" | tr '\n' ' ' | sed 's/  */ /g')
dep_lists=$(printf '%s\n' "$joined" | grep -o "depends on axioms: \[[^]]*\]" || true)
n_dep=$(printf '%s\n' "$dep_lists" | grep -c "depends on axioms:" || true)
n_none=$(printf '%s\n' "$joined" | grep -o "does not depend on any axioms" | wc -l | tr -d ' ')
seen=$((n_dep + n_none))
bad=$(printf '%s\n' "$dep_lists" | sed 's/.*\[//; s/\]//' | tr ',' '\n'   | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' | grep -v '^$'   | grep -vxE "propext|Classical\.choice|Quot\.sound" || true)
if [ "$seen" != "$n" ] || [ -n "$bad" ]; then
  echo "$out"; echo "axiom audit failed: $seen of $n reported; other axioms: $bad"; exit 1
fi
echo "ok: $n theorems use only propext, Classical.choice, Quot.sound"

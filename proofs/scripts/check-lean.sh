#!/bin/sh
# Build and axiom-audit the Keccak Lean 4 refinement proofs (and extracted/binary proofs when requested).
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

audit_audit_file() {
  dir=$1
  audit_file=$2
  out=$(cd "$dir" && lake env lean "$audit_file" 2>&1) || {
    echo "$out"
    echo "FAIL: $dir/$audit_file failed to elaborate"
    exit 1
  }
  n=$(grep -c "^#print axioms" "$dir/$audit_file")
  # Join wrapped Lean #print axioms lines before extracting [...] lists so multi-line
  # axiom lists cannot bypass the disallowed-axiom check.
  joined=$(printf '%s\n' "$out" | tr '\n' ' ' | sed 's/  */ /g')
  dep_lists=$(printf '%s\n' "$joined" | grep -o "depends on axioms: \[[^]]*\]" || true)
  n_dep=$(printf '%s\n' "$dep_lists" | grep -c "depends on axioms:" || true)
  n_none=$(printf '%s\n' "$joined" | grep -o "does not depend on any axioms" | wc -l | tr -d ' ')
  seen=$((n_dep + n_none))
  bad=$(printf '%s\n' "$dep_lists" | sed 's/.*\[//; s/\]//' | tr ',' '\n'     | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' | grep -v '^$'     | grep -vxE "propext|Classical\.choice|Quot\.sound" || true)
  if [ "$seen" != "$n" ] || [ -n "$bad" ]; then
    echo "$out"
    echo "FAIL: $dir axiom audit failed ($seen/$n reported; disallowed axioms: $bad)"
    exit 1
  fi
  echo "PASS: $dir ($n theorems audited; only propext, Classical.choice, Quot.sound)"
}

echo "=== 1. Checking proofs/lean ==="
(cd lean && lake build)
if grep -rnwE "sorry|admit|native_decide|bv_decide" lean/Spec lean/ProofCommon lean/Keccak lean/Spec.lean lean/ProofCommon.lean lean/Keccak.lean    || grep -rnE "^[[:space:]]*(private[[:space:]]+)?(axiom|opaque) " lean/Spec lean/ProofCommon lean/Keccak; then
  echo "FAIL: forbidden token found in proofs/lean"
  exit 1
fi
audit_audit_file lean Audit.lean

if [ "${1:-}" = "--all" ] || [ "${1:-}" = "--extracted" ]; then
  echo "=== 1b. Checking proofs/lean-extracted ==="
  sh lean-extracted/check.sh
fi

if [ "${1:-}" = "--all" ] || [ "${1:-}" = "--x86" ]; then
  echo "=== 2. Checking proofs/lean-bin-x86/keccak-permute ==="
  (cd lean-bin-x86/keccak-permute && lake build)
  if grep -rnwE "sorry|admit|native_decide|bv_decide" lean-bin-x86/keccak-permute/KeccakX86 lean-bin-x86/keccak-permute/KeccakX86.lean      || grep -rnE "^[[:space:]]*(private[[:space:]]+)?(axiom|opaque) " lean-bin-x86/keccak-permute/KeccakX86; then
    echo "FAIL: forbidden token found in lean-bin-x86/keccak-permute"
    exit 1
  fi
  audit_audit_file lean-bin-x86/keccak-permute Audit.lean

  echo "=== 3. Checking proofs/lean-bin-x86/keccak-avx512 ==="
  (cd lean-bin-x86/keccak-avx512 && lake build)
  if grep -rnwE "sorry|admit|native_decide|bv_decide" lean-bin-x86/keccak-avx512/KeccakAvx lean-bin-x86/keccak-avx512/KeccakAvx.lean      || grep -rnE "^[[:space:]]*(private[[:space:]]+)?(axiom|opaque) " lean-bin-x86/keccak-avx512/KeccakAvx; then
    echo "FAIL: forbidden token found in lean-bin-x86/keccak-avx512"
    exit 1
  fi
  audit_audit_file lean-bin-x86/keccak-avx512 Audit.lean

  echo "=== 3b. Checking proofs/sail-x86-crosscheck ==="
  (cd sail-x86-crosscheck && lake build)
  if grep -rnwE "sorry|admit|native_decide|bv_decide" sail-x86-crosscheck/SailX86CrossCheck sail-x86-crosscheck/SailX86CrossCheck.lean      || grep -rnE "^[[:space:]]*(private[[:space:]]+)?(axiom|opaque) " sail-x86-crosscheck/SailX86CrossCheck; then
    echo "FAIL: forbidden token found in sail-x86-crosscheck"
    exit 1
  fi
  audit_audit_file sail-x86-crosscheck Audit.lean
  python3 -I -B sail-x86-crosscheck/check_coverage.py
fi

if [ "${1:-}" = "--all" ] || [ "${1:-}" = "--arm64" ]; then
  echo "=== 4. Checking proofs/lean-bin ==="
  sh lean-bin/check.sh
fi

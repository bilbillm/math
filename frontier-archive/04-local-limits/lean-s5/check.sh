#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if command -v sha256sum >/dev/null 2>&1; then
  verify=(sha256sum -c)
elif command -v shasum >/dev/null 2>&1; then
  verify=(shasum -a 256 -c)
else
  echo 'sha256sum or shasum is required.' >&2
  exit 2
fi
"${verify[@]}" SHA256SUMS
mathlib="${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned Mathlib checkout.}"
mathlib="$(cd -- "$mathlib" && pwd -P)"
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$mathlib" rev-parse HEAD)" = "$pin"
python3 -I -B - "$mathlib" <<'PY'
from pathlib import Path
import json, subprocess, sys
root = Path(sys.argv[1])
def git(where,*args):
    return subprocess.check_output(["git","-C",str(where),*args],text=True).strip()
assert not git(root,"status","--porcelain","--untracked-files=no")
deps = json.loads((root/"lake-manifest.json").read_text())["packages"]
assert len(deps)==8
for record in deps:
    d=root/".lake"/"packages"/record["name"]
    assert git(d,"rev-parse","HEAD")==record["rev"]
    assert not git(d,"status","--porcelain","--untracked-files=no")
print("Verified Mathlib and eight dependency checkouts.")
PY
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cp lean-toolchain *.lean "$work/"
cd "$work"
export LEAN_PATH=.
unset LEAN_SRC_PATH LEAN_SYSROOT
ver="$(lean --version)"
printf '%s\n' "$ver"
if [[ "$ver" != *"version 4.36.0,"* || "$ver" != *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]]; then
  echo "Expected the tagged Lean 4.36.0 release." >&2; exit 2
fi
export LEAN_PATH="$PWD:$mathlib/.lake/build/lib/lean"
for dep in Cli LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets; do
  export LEAN_PATH="$LEAN_PATH:$mathlib/.lake/packages/$dep/.lake/build/lib/lean"
done
lean -j1 -s65536 -o Hidden.olean Hidden.lean 2>&1 | tee build.log
python3 -I -B - <<'PY'
from pathlib import Path
import re
text=Path('build.log').read_text()
reports=dict(re.findall(r"^'LocalLimits\.Hidden\.(\w+)' depends on axioms: \[(.*?)\]$",text,re.M))
required={'extract_squares', 'ray', 'ell4_pos', 'ell4_pert', 'not_quadratic_sos', 'not_polynomial_sos', 'CL_nonneg', 'pert_zero', 'poles', 'hidden_on_kernel', 'hidden_on_valley', 'normal_completion', 'restricted_sos', 'exposed_not_sos'}
assert len(required)==14 and set(reports)==required, reports.keys()
assert all(set(s.split(', ')) <= {"propext","Classical.choice","Quot.sound"} for s in reports.values())
assert "warning:" not in text and "error:" not in text
print("PASS: 14 reports; only propext, Classical.choice, Quot.sound.")
PY

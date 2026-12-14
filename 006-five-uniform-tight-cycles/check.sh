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
python3 -I -B -c 'import sys; assert __debug__ and sys.version_info >= (3,10)'
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
python3 -I -B certificate/certificate5.py | tee "$work/python.out"
cmp "$work/python.out" certificate/check5.log
echo 'Python certificate replay matched.'
if [ "${1:-}" = "--python-only" ]; then exit 0; fi
if [ "$#" != 0 ]; then echo "usage: bash check.sh [--python-only]" >&2; exit 2; fi

# The freshly generated source is checked against 81 source digests before compilation.
cp lean-toolchain "$work/"
mkdir "$work/certificate" "$work/formal"
cp certificate/certificate5.py "$work/certificate/"
cp formal/*.lean formal/*.py formal/LEAN-SHA256 "$work/formal/"
cd "$work"
python3 -I -B formal/genfive.py
cd formal
python3 -I -B genmark.py
"${verify[@]}" LEAN-SHA256
export LEAN_PATH=.
unset LEAN_SRC_PATH LEAN_SYSROOT
ver="$(lean --version)"
printf '%s\n' "$ver"
if [[ "$ver" != *"version 4.36.0,"* || "$ver" != *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]]; then
  echo "Expected the tagged Lean 4.36.0 release." >&2; exit 2
fi
read -ra levels < Five.order
modules=(FiveBits FiveAugment "${levels[@]}" FiveWindows FiveTrees FiveMark
         FiveBridge FiveSquares FiveHom FiveBoxes FivePatterns FiveSamples FiveOrdinary)
test "${#modules[@]}" = 81
for mod in "${modules[@]}"; do
  printf 'Compiling %s\n' "$mod"
  lean -j1 -s65536 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
done
python3 -I -B - <<'PY'
import re
from pathlib import Path
log = Path('build.log').read_text()
reports = dict(re.findall(r"^'TightTuran\.Five\.(\w+)' depends on axioms: \[(.*?)\]$", log, re.M))
assert len(reports) == 19 and {'direct_hom_free_bound','ordinary_bound'} <= reports.keys()
for name, names in reports.items():
    assert set(names.split(', ')) <= {'propext','Classical.choice','Quot.sound'}, (name, names)
assert 'sorry' not in log and 'warning:' not in log
print('PASS: 81 modules rebuilt; 19 axiom reports within the Lean standard set.')
PY

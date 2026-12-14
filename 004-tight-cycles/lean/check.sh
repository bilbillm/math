#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
: "${MATHLIB_ROOT:?Pass the path to a built mathlib4 git checkout in MATHLIB_ROOT}"
MATHLIB_ROOT="$(cd "$MATHLIB_ROOT" && pwd)"
[[ "$(git -C "$MATHLIB_ROOT" rev-parse HEAD)" == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
python3 - "$MATHLIB_ROOT" <<'PY'
from pathlib import Path
import subprocess, json, sys
r=Path(sys.argv[1])
for pkg in json.loads((r/'lake-manifest.json').read_text())['packages']:
    d=r/'.lake/packages'/pkg['name']
    got=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
    if got!=pkg['rev']: raise SystemExit('dependency revision mismatch: '+pkg['name'])
    print(pkg['name'],got)
PY
tmp="$(mktemp -d)"
cp "$HERE"/*.lean "$HERE"/lean-toolchain "$tmp"/
cd "$tmp"
unset LEAN_PATH
export LEAN_PATH=".:$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)"
lean --version | tee lean-version.txt
grep -q '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' lean-version.txt
sha256sum *.lean
if grep -En '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx)\b' *.lean; then exit 1; fi
lean -j1 -DwarningAsError=true -o TightCycles.olean TightCycles.lean | tee TightCycles.log
grep -Fq "'Tight.tight_cycle_pow' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.tight_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.tight_cycle_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.hypergraph_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.lee_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.sidExp_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.sidExp_eps' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.lee_61_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.strict_host' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.strict_sidExp' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.tight_limit' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
grep -Fq "'Tight.lee_conjecture_6_1' depends on axioms: [propext, Classical.choice, Quot.sound]" TightCycles.log
echo 'Clean source build passed.'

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
cp "$HERE"/BoundedGap.lean "$HERE"/PointerGap.lean "$HERE"/lean-toolchain "$tmp"/
: "${TIGHT_SOURCE:=$HERE/../../004-tight-cycles/lean/TightCycles.lean}"
cp "$TIGHT_SOURCE" "$tmp"/TightCycles.lean
cd "$tmp"
unset LEAN_PATH
export LEAN_PATH=".:$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)"
lean --version | tee lean-version.txt
grep -q '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' lean-version.txt
sha256sum *.lean
echo '4f27d9ef950b2535936f5eb69f97655709e11fabd2415768c9247efa891ba4a1  PointerGap.lean' | sha256sum -c -
echo '07d1a68476041f980615e89cf4d9aa69f93691dac2873010c135ab0721796654  BoundedGap.lean' | sha256sum -c -
echo '1fcfff6190994c71ecbb468a0f4a31e1343caa94cf48f6b31295b6925982c276  TightCycles.lean' | sha256sum -c -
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
lean -j1 -DwarningAsError=true -o BoundedGap.olean BoundedGap.lean | tee BoundedGap.log
grep -Fq "'Tight.Turn.tight_cycle_pow' depends on axioms: [propext, Classical.choice, Quot.sound]" BoundedGap.log
grep -Fq "'Tight.Turn.tight_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]" BoundedGap.log
grep -Fq "'Tight.Turn.ordered_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" BoundedGap.log
grep -Fq "'Tight.Turn.hypergraph_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" BoundedGap.log
grep -Fq "'Tight.Turn.additive_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" BoundedGap.log
grep -Fq "'Tight.Turn.bounded_gap' depends on axioms: [propext, Classical.choice, Quot.sound]" BoundedGap.log
grep -Fq "'Tight.Turn.triple_gap' depends on axioms: [propext, Classical.choice, Quot.sound]" BoundedGap.log
lean -j1 -DwarningAsError=true -o PointerGap.olean PointerGap.lean | tee PointerGap.log
grep -Fq "'Tight.Ptr.marginal' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.injective_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.series_le' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.choose_M' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.finite_host' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.lower_long' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.lower_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.sharp_additive' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
grep -Fq "'Tight.Ptr.triple_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]" PointerGap.log
echo 'Clean source build passed.'

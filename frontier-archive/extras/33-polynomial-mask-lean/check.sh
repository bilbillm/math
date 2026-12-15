#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then
  printf 'Usage: bash check.sh /path/to/mathlib4\n' >&2
  exit 2
fi
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
fixed=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
mathlib="$(cd "$1" && pwd -P)"
if [[ $(git -C "$mathlib" rev-parse --show-toplevel 2>/dev/null || true) == "$mathlib" ]]; then
  [[ $(git -C "$mathlib" rev-parse HEAD) == "$fixed" ]]
  git -C "$mathlib" diff --quiet "$fixed" -- Mathlib lakefile.lean lake-manifest.json lean-toolchain
else
  : "${MATHLIB_SOURCE_ARCHIVE:?Set MATHLIB_SOURCE_ARCHIVE to the official pinned codeload archive when no Git metadata is present}"
  python3 - "$mathlib" "$MATHLIB_SOURCE_ARCHIVE" "$fixed" <<'PY_ARCHIVE'
import hashlib, pathlib, sys, tarfile
root, arc = map(pathlib.Path, sys.argv[1:3])
fixed=sys.argv[3]
with arc.open("rb") as f:
    sha=hashlib.file_digest(f,"sha256").hexdigest()
assert sha=="0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f"
prefix=f"mathlib4-{fixed}/"
seen=set()
need={"lakefile.lean","lake-manifest.json","lean-toolchain"}
with tarfile.open(arc,"r|gz") as t:
    for m in t:
        if not m.isfile():
            continue
        assert m.name.startswith(prefix), m.name
        rel=m.name[len(prefix):]
        if rel.startswith("Mathlib/") and rel.endswith(".lean") or rel in need:
            p=root/rel
            assert p.is_file() and not p.is_symlink()
            assert t.extractfile(m).read()==p.read_bytes(), rel
            seen.add(rel)
local={p.relative_to(root).as_posix() for p in (root/"Mathlib").rglob("*.lean")}
assert seen==local|need
print("Official Mathlib source archive and extracted proof sources match.")
PY_ARCHIVE
fi
python3 - "$mathlib" <<'PY_PINS'
import json, pathlib, subprocess, sys
p=pathlib.Path(sys.argv[1])
m=json.loads((p/'lake-manifest.json').read_text())
assert len(m['packages']) == 8
for item in m['packages']:
    d=p/m['packagesDir']/item['name']
    head=subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()
    assert head==item['rev'], (d.name,head)
    subprocess.run(['git','-C',d,'diff','--quiet',head],check=True)
PY_PINS
export PATH="$(cd "$mathlib" && lake env printenv PATH)"
export LEAN_PATH="$(cd "$mathlib" && lake env printenv LEAN_PATH)"
version="$(lean --version)"
[[ "$version" == 'Lean (version 4.36.0,'* ]] || { echo "Need Lean 4.36.0" >&2; exit 1; }
echo "$version"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src/PolynomialMask.lean" "$tmp/"
cd "$tmp"
lean -j1 PolynomialMask.lean 2>&1 | tee check.log
[[ $(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' check.log) -eq 6 ]]
! grep -Eq 'error:|warning:|sorryAx' check.log
printf 'PASS six statements, standard axioms only.\n'


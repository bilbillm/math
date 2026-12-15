"""Verify the file digests, typeset matrix strings and finite certificate."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def inventory():
    count = 0
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ', 1)
        path = (ROOT/name).resolve()
        if not path.is_relative_to(ROOT) or sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f'digest mismatch: {name}')
        count += 1
    print('PASS package digests:', count)


def printed():
    f = ROOT/'frozen'/'bk-sharp-v1'/'gram.json'
    src = (ROOT/'BKCornerLimits.tex').read_text(encoding='utf-8').split(r'\appendix')[1]
    data = json.loads(f.read_text(encoding='utf-8'))
    keys = ['main00','main11','EO0','EO1','OE0','OE1','EO01','EO10','EO11','main10']
    labels = ['D_U','D_V','F_0','F_1','G_0','G_1','c_{01}','c_{10}','c_{11}','D_Z']
    rows = re.findall(
        r'^(.*?)&\\\((\d),(\d)\\\)&\\\(([-0-9/]+)\\\)&\\\(([-0-9/]+)\\\)',
        src, flags=re.M)
    if len(rows) != 67 or set(keys) != set(data):
        raise ValueError('wrong number of rows or block labels')
    ix = 0
    for key, label in zip(keys, labels):
        for j, (a, b) in enumerate(data[key]):
            lab, u, v, r, s = rows[ix]
            ix += 1
            if (not 1 <= int(v) <= int(u)
                or int(u)*(int(u)-1)//2 + int(v)-1 != j
                or (r, s) != (a, b)
                or lab != (r'\(' + label + r'\)' if j == 0 else '')):
                raise ValueError((key, j, 'wrong position or rational pair'))
    digest = ''.join(re.findall(r'\\texttt{([0-9a-f]{32})}', src))
    if digest != sha256(f.read_bytes()).hexdigest():
        raise ValueError('wrong digest printed in Appendix B')
    print('PASS TeX: 67 rational pairs and embedded JSON digest')


def run(script, expected, isolate):
    options = ['-I', '-B'] if isolate else ['-B']
    result = subprocess.run([sys.executable, *options, str(ROOT/script)],
                            check=True, stdout=subprocess.PIPE, text=True)
    if result.stdout != (ROOT/expected).read_text(encoding='utf-8'):
        raise ValueError('successful exit but unexpected output: ' + script)
    print(result.stdout, end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sympy', action='store_true', help='also run SymPy 1.14.0 verifier')
    args = parser.parse_args()
    inventory()
    printed()
    run('frozen/bk-sharp-v1/check.py', 'frozen/bk-sharp-v1/replay.log', True)
    if args.sympy:
        run('independent/independent_sympy.py', 'independent/sympy.log', False)


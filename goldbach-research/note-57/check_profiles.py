"""Exact finite tests for Note 57; not tests of the analytic estimates."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import prod
from pathlib import Path

draft = Path(__file__).with_name("AggregateProfiles-57.md")
assert sha256(draft.read_bytes()).hexdigest() == (
    "36e3bb45ee60c7874bb7adbb2c5f845de0d6c63a3cbccd0af0ddb365a70938d1"
)


def local(p, v):
    """Direct sum over exponents with exact geometric tail beyond v."""
    ans = {(i, j): F(0) for i, j in product(range(2), repeat=2)}
    for i, j in product(range(v + 2), repeat=2):
        a, b = min(i, j), max(i, j)
        if a > v or (a != b and a < v):
            continue
        # v is the valuation of n. After removal of p^a, at least one
        # of the two labels and n must not have a common p left over.
        singular = F(p, p-1) if (b > a or a < v) else 1-F(1,(p-1)**2)
        tail = F(p, p-1) if b == v+1 else 1
        ans[int(i > 0), int(j > 0)] += singular * tail / p**b
    assert sum(ans.values()) == F(p*p,(p-1)**2)
    return {k:w/sum(ans.values()) for k,w in ans.items()}


def check_local():
    count = 0
    for p in range(2, 200):
        if any(p % i == 0 for i in range(2, p)):
            continue
        for v in range(int(p == 2), 18):
            row = local(p, v)
            r = F(1,p)
            assert row[1,1] == (r if v else 0)
            assert row[0,1]+row[1,1] == row[1,0]+row[1,1] == r
            assert row[0,0] == 1-(1 if v else 2)*r
            if not v:
                for (i,j), w in row.items():
                    ratio = w/(r**(i+j)*(1-r)**(2-i-j))
                    assert ratio <= F(p,p-1)**(i+j)
                    if i+j < 2:
                        assert ratio >= 1-F(1,(p-1)**2)
            count += 1
    print("Local factors, marginals and ratios:", count)


def subsets(xs):
    for i in range(len(xs)+1):
        yield from combinations(xs,i)


def terms(xs):
    # Only the radical matters, even for nonsquarefree y.
    return {prod(t):(-1)**len(t) for t in subsets(xs)}


def check_decomposition():
    count = 0
    for g in subsets((2,3,5,7)):
        if not g:
            continue
        for y in subsets((11,13,17,19)):
            small, rough, both = terms(g), terms(y), terms(g+y)
            for u in sorted({prod(g), *[d for d in both if d >= prod(g)]}):
                for U in [u, F(2*u+1, 2)]:
                    alpha = -sum(sign for d,sign in both.items() if d <= U)
                    pieces = [(sign, sum(c for m,c in small.items() if m*d <= U))
                              for d,sign in rough.items() if U < d*prod(g) and d <= U]
                    assert -sum(s*a for s,a in pieces) == alpha
                    assert abs(alpha) <= sum(abs(a) for _,a in pieces)
                    count += 1
    print("Divisor decomposition and endpoint tests:", count)


if __name__ == "__main__":
    check_local()
    check_decomposition()
    print("PASS")

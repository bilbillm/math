"""Finite exact checks for BoundaryEnergy-78. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd
from collections import Counter
from itertools import product
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "6d86249dc1bda3ad434338758aab8387d7931ad16592ddea67d60a403a1f3625"
assert sha256(Path(__file__).with_name("BoundaryEnergy-78.md").read_bytes()).hexdigest() == EXPECTED


@lru_cache(maxsize=None)
def c(q, m):
    # Independent integer Ramanujan sums by subtracting smaller grids.
    return q*int(m%q == 0) - sum(c(d, m) for d in range(1, q) if q%d == 0)


def mu(d):
    return c(d, 1)


def divs(k):
    return [d for d in range(1, k+1) if k%d == 0]


def coeffs(terms):
    v = Counter()
    for k, w in terms:
        v[k] += w
    return {k:w for k,w in v.items() if w}


def mul(p,q):
    return coeffs((tuple(a+b for a,b in zip(i,j)),u*v)
                  for i,u in p.items() for j,v in q.items())


def power_factors(a,b):
    f = coeffs([((0,),1),((a,),-1),((b,),-1)])
    return f


# (7): parity folding and exact full-period orthogonality.
fold = orthog = 0
for r in range(1, 101):
    for m in range(1, 201):
        if r % 2:
            assert c(r,2*m) == c(r,m)
        assert c(2*r,2*m) == gcd(r,2)*c(r,m)
        fold += 1
    for s in range(1, 101):
        period = r*s // gcd(r,s)
        phi = sum(gcd(r,j)==1 for j in range(1,r+1))
        assert sum(c(r,m)*c(s,m) for m in range(period)) == (r==s)*phi*period
        orthog += 1


# (14)-(15): all shifts in the possible exponent range, not just shift zero.
alphabet = list(product(range(-2,3), repeat=2))
polys = {v:power_factors(*v) for v in alphabet}
pairs = [(a,b,mul(polys[a],polys[b])) for a,b in product(alphabet,repeat=2)]
slots = balanced = unbalanced = 0
for a1,a2,f in pairs:
    for a3,a4,g in pairs:
        h = mul(f,g)
        v = a1,a2,a3,a4
        t = [j[0] for j in v]
        line = all(x==y!=0 for x,y in v) and len(set(map(abs,t)))==1
        for b in range(-8,9):
            val = h.get((-b,),0)
            slots += 1
            if line and sum(t)+b==0 and sum(t)==0:
                assert val == 33
                balanced += 1
            elif line and sum(t)+b==0 and abs(sum(t))==2*abs(t[0]):
                assert val == 28
                unbalanced += 1
            else:
                assert val <= 26

assert (balanced, unbalanced)==(12,16)
assert 19*33 < 26**2
assert 33-6+4==31 and 33-7+4==30 and 31-28==3
assert Fraction(1,6)-Fraction(1,16)-Fraction(125,1536) == Fraction(35,1536)
print("PASS:", fold, "parity cases;", orthog, "Ramanujan products;",
      slots, "shifted coefficient tests;", balanced, "balanced,",
      unbalanced, "unbalanced exceptional cases")

#!/usr/bin/env python3
"""Finite identity checks for Note 55. No analytic bound is certified here."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError('Use Python without -O.')
path = Path(__file__).resolve().parent / 'OppositeSigns-55.md'
assert sha256(path.read_bytes()).hexdigest() == '0111878c67202c8c6f8944c3f35e816b34fffbb005cd612063108eec3ffdce46'


@lru_cache(None)
def div(n):
    return tuple(x for x in range(1,n+1) if n%x == 0)


@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in div(n) if d<n)


@lru_cache(None)
def phi(n):
    return sum(gcd(i,n)==1 for i in range(1,n+1))


@lru_cache(None)
def ram(q,x):
    return sum(d*mu(q//d) for d in div(gcd(q,x)))


count = 0
for g,H in [(2,2),(2,8),(3,9),(6,12),(6,18),(10,40),(15,45),(30,30)]:
    for y in range(1,101):
        if gcd(y,g)>1:
            continue
        for U in range(1,36):
            raw = -sum(mu(d) for d in div(H*y) if d<=U)
            rhs = -sum(mu(d)*sum(mu(e) for e in div(g) if e*d<=U)
                       for d in div(y) if U<d*g and d<=U)
            assert raw==rhs
            count += 1
print('PASS (7): signed divisor identity', count)


# The toy cofactor is required to avoid 2 and 3. An extra test
# on the presence of 5,7,11 models the proxy in (15).
P0 = (2,3)
P1 = (5,7,11)
rad = prod(P0+P1)
for cut in range(5):
    def test(u):
        return int(gcd(6,u)==1 and sum(u%p==0 for p in P1)<cut)
    coef = {t:sum(mu(t//d)*test(d) for d in div(t)) for t in div(rad)}
    rho = sum(F(v,t) for t,v in coef.items())
    assert rho == F(sum(test(u) for u in range(1,rad+1)),rad)
    for qp in [1,2,3,4,6,8,9,12,18,27,36]:
        assert sum(F(v,t) for t,v in coef.items() if t%qp==0)==F(mu(qp),phi(qp))*rho
print('PASS (18): inclusion-exclusion, including nonsquarefree moduli')

count = 0
for r in range(1,31):
    for s in range(1,31):
        if gcd(r,s)>1:
            continue
        for q in range(1,81):
            a,b=q//gcd(q,r),q//gcd(q,s)
            v=F(mu(a)*mu(b),phi(a)*phi(b))
            assert v==F(ram(q,r)*ram(q,s),phi(q)**2)
            assert mu(q) or v==0
            count += 1
print('PASS (24): both Ramanujan factors and nonsquarefree vanishing', count)

count = 0
for p in [2,3,5,7,11,13,17,19,29,31,113,313]:
    for v in range(1,81):
        loc = F(p,p-1)*sum(F(1,p**i) for i in range(1,v))
        loc += F(1,p**v)*(1-F(1,(p-1)**2))
        loc += F(2*p,p-1)*F(1,p**v*(p-1))
        assert loc==F(p,(p-1)**2)
        count += 1
print('PASS (27): prime/valuation cases with exact geometric tail', count)

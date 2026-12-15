"""Finite consistency checks only; not a proof of an asymptotic estimate."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O; assertions are the checks.")
folder = Path(__file__).resolve().parent.parent / "papers"
assert sha256((folder / "47-48-spectral-pair.pdf").read_bytes()).hexdigest() == "a2feaf9c62bcaf253966c9196b53b73e93024c174ccf651738e3d2f399896328"
assert sha256((folder / "47-48-spectral-pair.tex").read_bytes()).hexdigest() == "0c9cde43bcf5089a469525a2084d0bf7c9f7c7bd390981bdb5f37d64e6c2ff4a"
print("PASS: 47-48-spectral-pair PDF and TeX fingerprints")

@lru_cache(maxsize=None)
def mu(x):
    t=1
    for q in range(2,x+1):
        if x%q:continue
        x//=q
        if x%q==0:return 0
        t=-t
    return t
@lru_cache(maxsize=None)
def c(q,x):
    return sum(d*mu(q//d) for d in range(1,q+1) if not q%d and not x%d)
def phi(q):return sum(gcd(v,q)==1 for v in range(1,q+1))
def smooth(d,q):
    while d>1:
        g=gcd(d,q)
        if g==1:return False
        d//=g
    return True
@lru_cache(maxsize=None)
def m(n,q=1):
    return sum((F(mu(j),j) for j in range(1,n+1) if gcd(j,q)==1),F(0))
def mq(u,q):
    return sum((F(mu(j),j) for j in range(q,u+1,q)),F(0))
from math import prod
for k,moment in [(3,F(131,128)),(4,F(99,128))]:
    co={1:F(1,2),-1:F(1,2),k:F(1,4),-k:F(1,4)}
    assert sum(prod(co[x] for x in row) for row in product(co,repeat=4) if sum(row)==0)==moment
print('PASS: two finite examples via exact ordered zero-sum quadruples')
for a1,a2,b1,b2 in product(range(-5,6),repeat=4):
    d2=(a1-b1)**2+(a2-b2)**2
    a=a1*a1+a2*a2;b=b1*b1+b2*b2
    assert d2**2<=3*(a*a+3*b*b-4*(a1*b1+a2*b2)*b)
print('PASS: quartic convexity inequality for 14641 integer vector pairs')
for q in range(1,48,2):
    if not mu(q):continue
    for u in range(1,121):
        for j in (1,2):
            # Divide component of A_q E by sqrt(u/q); m tracks the full shifted denominator.
            comp=sum((m(u//(q*v))/v for v in range(1,u//q+1)
                      if smooth(v,2*q) and gcd(v,2)==j),F(0))
            assert comp==q*mq(u,j*q)/mu(j*q)
print('PASS: odd and even shift components with repeated factors of two')
pr=(3,5,7,11)
b={p:F(p-1,p*p) for p in pr}
D={p:F(2*p+1,2*p) for p in pr}
mass=F(0);model=F(0)
for row in product((0,1),repeat=len(pr)):
    wt=prod((b[p] if j else 1)/(1+b[p]) for p,j in zip(pr,row))
    mass+=wt
    model+=wt*prod(D[p] for p,j in zip(pr,row) if j)
assert mass==1
c0=prod((1-F(1,p))*(1+b[p]) for p in pr)/2
assert c0*model==prod((1-F(1,p))*(1+b[p]*D[p]) for p in pr)/2
print('PASS: finite independent prime selection and Euler factor, rational test D_p')
for th in [F(101,100),F(11,10),F(5,4),F(4,3),F(149,100)]:
    a=F(9,10)*(3-2*th)/(2*th-2)
    b=(a/(3-2*th)+1/(2*th-2))/2
    assert a < (3-2*th)*b and (2*th-2)*b<1
assert F(1,8)<F(1,7) and 7*(F(1,8)+F(1,7))/2<1
print('PASS: admissible interval exponents at six interior examples; no zero hypothesis tested')

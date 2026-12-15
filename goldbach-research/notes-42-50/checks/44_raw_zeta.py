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
assert sha256((folder / "44-raw-zeta.pdf").read_bytes()).hexdigest() == "eb1a7843c271b9bd0f088ad346035b0e9f14719dcbd39829cfab86a388bf1d01"
assert sha256((folder / "44-raw-zeta.tex").read_bytes()).hexdigest() == "2fac7b6c1a723379fa503fada545692de24053c3be0d7b215419558809402b21"
print("PASS: 44-raw-zeta PDF and TeX fingerprints")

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
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def alpha(a,u):
    return -sum(mu(d) for d in range(1,u+1) if not a%d)
n=152587890626
u=5
assert u**16<n<(u+1)**16
for (a,p,b,l,s) in [(631,121071877,637,119609947,1),
                    (631,120955951,635,120101867,0),
                    (631,120950351,645,118245301,-1)]:
    assert a*p+b*l==n and prime(p) and prime(l) and min(p,l)>u
    for v in [a,b]: assert v**3<=n<v**4
    assert alpha(a,u)*alpha(b,u)==s
print('PASS: example, three exact decompositions, six primes, ranges and three weight signs')

# Even and unrestricted finite Ramanujan expansions.
def m(q,u):
    return sum(F(mu(d),d) for d in range(q,u+1,q))
for u in range(2,50):
    coeff=[m(q,u) for q in range(1,u+1)]
    for x in range(1,128):
        assert -alpha(x,u)==sum(v*c(q,x) for q,v in enumerate(coeff,1))
        if x%2==0:
            assert sum(v*v*c(q,x) for q,v in enumerate(coeff,1))==sum(
                       (m(q,u)**2+m(2*q,u)**2)*c(q,x) for q in range(1,u+1,2))
    for q in range(u//2+1,u+1):
        assert m(q,u)==F(mu(q),q) and not m(2*q,u)
print('PASS: finite expansion, even regrouping and top half band for 48 cutoffs')

# Complete congruence average of the two-label test of Lemma 3.
for r in range(1,30):
    p,l=31,37
    for d in range(1,14):
        for b in range(1,18):
            assert sum(c(r,p*d*i+l*b) for i in range(r))==r*(d%r==0)*c(r,l*b)
    for f in range(1,14):
        assert sum(c(r,l*f*j) for j in range(r))==r*(f%r==0)*phi(r)
    for x in range(1,130):
        assert sum(c(t,x) for t in range(1,r+1) if r%t==0)==r*(x%r==0)
for q,r in product(range(1,48,2),repeat=2):
    assert sum(c(q,2*x)*c(r,2*x) for x in range(q*r))==q*r*(q==r)*phi(q)
print('PASS: both section means, divisibility indicator and even orthogonality on 576 modulus pairs')

assert 1+F(3,4)+F(1,16)==F(29,16)
assert F(45,16)-F(15,8)==F(15,16)
assert F(3,4)+F(1,16)+F(1,8)==F(15,16)
assert 1+2*F(15,16)==F(23,8)
assert F(1,8)+F(1,16)+F(1,16)==F(1,4)
for theta in [F(1,2),F(7,8),F(1)]:
    u=(7+theta)/8
    assert 1+2*u==(11+theta)/4==3+(4*theta-4)/16
    assert 8*u-7==theta and 16*u-15==2*theta-1
print('PASS: power ledger for the projection and the two exponent conversions')

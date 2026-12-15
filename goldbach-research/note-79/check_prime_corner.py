"""Finite exact checks for PrimeCorner-79r1. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd
from itertools import product
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "234461a56e7ced1b3f96fc99f374d3bcbd1b7285401b39a6c0e2aa91e36d2d7b"
assert sha256(Path(__file__).with_name("PrimeCorner-79r1.md").read_bytes()).hexdigest() == EXPECTED


@lru_cache(maxsize=None)
def c(q, m):
    # Independent integer Ramanujan sums by subtracting smaller grids.
    return q*int(m%q == 0) - sum(c(d, m) for d in range(1, q) if q%d == 0)


def mu(d):
    return c(d, 1)


def divs(k):
    return [d for d in range(1, k+1) if k%d == 0]


def primes(n):
    return [p for p in range(2, n+1) if len(divs(p)) == 2]


def phi(u):
    return sum(gcd(j,u) == 1 for j in range(1,u+1))


# Dyadic elimination of composite labels above the largest-prime cut.
sieve = eligible = 0
for A in [32,64,128,256,512]:
    ps = primes(2*A)
    for U in range(2,8):
        if U*U >= A:
            continue
        for a in range(A,2*A):
            prime = a in ps
            largest = max(p for p in ps if a%p == 0)
            keep = largest*U <= 2*A
            assert any(a%p == 0 and A<=p<2*A for p in ps) == prime
            for V in (U,U+1):
                if V*U >= 2*A:
                    continue
                x = sum(mu(d) for d in divs(a) if d<=V)
                assert (0 if prime else x) == (x if keep else 0)
                eligible += int(keep and x != 0)
                sieve += 1


# (2): exact local ratios to the usual singular series. For p=a or b
# only the constant and first levels survive, as the labels are distinct.
local = 0
for p in primes(47):
    if p==2:
        continue
    for n in range(1,2*p+1):
        def h(q,a):
            d = q//gcd(q,a)
            return Fraction(mu(d),phi(d))
        usual = 1 + c(p,n)*h(p,1)**2
        at_p = 1 + c(p,n)*h(p,p)*h(p,1)
        rhs = 0 if n%p==0 else usual*Fraction(p-1,p-2)
        assert at_p == rhs and (n!=1 or h(p*p,1)==0)
        local += 1


# (15),(20): linear margins. Last row includes the closed upper endpoint;
# its open end sigma=0 is deliberately tested as a failure of strictness.
def margins(b,a,nu,l):
    return (2*l*a-nu, b-nu-(l-1)*a, (b-nu)-(2*nu-b-a),
            (b-nu)-(nu-b/2))
F = Fraction
for b,a,nu,l in [(2,F(3,8),F(5,4),2),(2,F(1,4),F(5,4),3)]:
    assert min(margins(F(b),a,nu,l))>0 and nu+2*a<=b
for j in range(193):
    s = F(j,1024)
    b,a,nu,l = F(7,4),F(1,4),F(5,4)-2*s,3
    vals = margins(b,a,nu,l)
    assert vals == (F(1,4)+2*s,2*s,6*s,F(1,8)+4*s)
    assert (min(vals)>0) == (s>0) and nu+2*a<=b


# Discrete endpoint bookkeeping for (24)-(29).
pairs = 0
for i in range(1,193):
    for j in range(1,257-i):
        s,t = F(i,1024),F(j,1024)
        I = F(7,4)-s-t
        cells = F(5,4)-2*s-2*t
        assert 2*I-(cells+F(1,2))==F(7,4)
        assert I+max(s,t)<F(7,4)
        assert F(3,2)-t+(F(1,4)-s)==I
        assert F(3,2)-s<I and F(3,2)<F(7,4)
        pairs += 1

# Coprime-product collisions: any two distinct positive reduced pairs
# solving the same congruence have a nonzero determinant divisible by q.
determinants = 0
for q in range(17,95):
    groups = {}
    for u,v in product(range(1,16), repeat=2):
        if gcd(u*v,q)==gcd(u,v)==1:
            key = u*pow(v,-1,q)%q
            row = groups.setdefault(key,[])
            for r,s in row:
                d = abs(u*s-v*r)
                assert d>=q and d%q==0
                determinants+=1
            row.append((u,v))
print("PASS:",sieve,"dyadic sieve tests,",eligible,"nonzero kept;",
      local,"local ratios;",pairs,"joint exponent cases;",
      determinants,"coprime determinants; graph margins exact")

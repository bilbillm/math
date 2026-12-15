"""Finite exact checks for FrequencyWidths-76r1. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "0276f39611c9bf0eed06122e119416f3c08d605eaeca581bcd6ff5df5305cb18"
assert sha256(Path(__file__).with_name("FrequencyWidths-76r1.md").read_bytes()).hexdigest() == EXPECTED


@lru_cache(maxsize=None)
def mu_over_phi(n):
    z = Fraction(1)
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return Fraction(0)
            z *= Fraction(-1, p-1)
        p += 1
    return z if n == 1 else z * Fraction(-1, n-1)


def h(q, a):
    return mu_over_phi(q//gcd(q, a))


@lru_cache(maxsize=None)
def c(q, m):
    # Independent integer Ramanujan sums by subtracting smaller grids.
    return q*int(m%q == 0) - sum(c(d, m) for d in range(1, q) if q%d == 0)


def mu(d):
    return c(d, 1)


def mob(y, b):
    return sum((Fraction(mu(j),j) for j in range(1,int(y)+1)
                if gcd(j,b)==1),Fraction())


def coeff(q, U):
    # Formal coefficients of each G_f + 1_{f=1}, before normalizing E_q.
    lhs, rhs = {}, {}
    for m in range(1,U+1):
        g = gcd(q,m)
        lhs[q//g] = lhs.get(q//g,0)-Fraction(mu(m)*g,m)
    for f in range(1,q+1):
        if q%f==0:
            rhs[f] = -mu(q//f)*mob(Fraction(U*f,q),q)
    assert all(lhs.get(f,0)==rhs.get(f,0) for f in set(lhs)|set(rhs))
    assert lhs.get(1,0)==-mu(q)*mob(Fraction(U,q),q)


groups=pieces=grids=0
for q in range(1,96):
    if mu(q):
        for U in range(1,96,2):
            coeff(q,U)
            groups+=1
        for b in (q,2*q):
            for j in range(1,32):
                assert mob(j,b)-mob(j-1,b)==Fraction(mu(j)*(gcd(j,b)==1),j)
                pieces+=1

# At lambda = 1/k, interior jumps lie at x_j=(j/k)^16.
# The test below is exact, including points at endpoint x=1.
for q in (1,3,5,7,15,21,35):
    for k in range(8,162):
        for j in range(k,k+12):
            if j**16>=2*k**16:
                break
            assert Fraction(j,k)**16==Fraction(j**16,k**16)
            def bval(s):
                return mob(s,q)**2 + Fraction(1,2)*mob(s//2,2*q)**2
            a0,b0=mob(j-1,q),mob((j-1)//2,2*q)
            da=Fraction(mu(j)*(gcd(q,j)==1),j)
            db=(Fraction(mu(j//2)*(gcd(2*q,j//2)==1),j//2)
                if j%2==0 else 0)
            assert bval(j)-bval(j-1)==(2*a0+da)*da+Fraction(1,2)*(2*b0+db)*db
            if j%2==0:
                assert Fraction(2*(j//2),k)**16==Fraction(j**16,k**16)
            grids+=1

# Continuous model for exact scaled frequency exponents and test margins.
u=Fraction(1,16)
d=Fraction(125,1536)
s=Fraction(77,48)
m=Fraction(1601,1024)
v=Fraction(2339,1536)
assert s==Fraction(5,3)-u and m==s-d/2 and v==s-d
assert 2*s-Fraction(7,8)==Fraction(7,3)
assert 4*m-Fraction(7,8)==4*v-1+2*(u+d)
assert m-Fraction(3,2)<Fraction(1,6)-u
assert 2*m-1-Fraction(1,8)>1+2*Fraction(23,48)
assert 45+5+23+50==123
assert Fraction(134,35)<4
print(f"PASS: {groups} divisor groupings, {pieces} coprime jumps, {grids} phase-grid tests.")
print("PASS: weak-tail exponents and band margins.")

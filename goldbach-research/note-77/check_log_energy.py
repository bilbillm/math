"""Finite exact checks for LogEnergy-77. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd
from collections import Counter
from itertools import product
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "27a129ced0e12c27dcbe85a1babd6e69ea18b0bfb89bde384017da0f6e262e02"
assert sha256(Path(__file__).with_name("LogEnergy-77.md").read_bytes()).hexdigest() == EXPECTED


@lru_cache(maxsize=None)
def c(q, m):
    # Independent integer Ramanujan sums by subtracting smaller grids.
    return q*int(m%q == 0) - sum(c(d, m) for d in range(1, q) if q%d == 0)


def mu(d):
    return c(d, 1)


def divs(k):
    return [d for d in range(1, k+1) if k%d == 0]


def mob(t, b=1):
    return sum((Fraction(mu(j), j) for j in range(1, int(t)+1) if gcd(j, b)==1), Fraction())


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


def inner(p,q):
    return sum(u*q.get(tuple(-v for v in i),0) for i,u in p.items())


gcd_checks = 0
for n in range(1,61):
    for d in range(1,41):
        q = n // gcd(d,n)
        for j in range(1,41):
            assert gcd(n,d*j) == gcd(n,d) * gcd(q,j)
            gcd_checks += 1
    for t in range(1,26):
        weighted = sum((Fraction(mu(m)*gcd(n,m),m) for m in range(1,t+1)),Fraction())
        assert weighted == sum(mu(d)*mob(t//d,n) for d in divs(n))
        left = sum((Fraction(mu(j)*gcd(n,j),j) for j in range(1,t+1)),Fraction())
        right = sum(mu(d)*sum(gcd(d,r)==1 for r in range(1,d+1))*mob(t//d,d)/d
                    for d in divs(n))
        assert left == right


# Four-slot signed constant terms; no floating-point tolerances.
alphabet = list(product(range(-2,3), repeat=2))
polys = {v:power_factors(*v) for v in alphabet}
pairs = [(a,b,mul(polys[a],polys[b])) for a,b in product(alphabet,repeat=2)]
slots = exceptional = 0
for a,b,f in pairs:
    for c,d,g in pairs:
        val = inner(f,g)
        t = [j[0] for j in (a,b,c,d)]
        eq = all(x==y!=0 for x,y in (a,b,c,d))
        line = eq and sum(t)==0 and len(set(map(abs,t)))==1
        assert (val==33 if line else val<=28)
        slots += 1
        exceptional += int(line)
assert 33**3 * 19 < 29**4
assert exceptional == 12


# Formula (21) as formal Laurent polynomials in theta, phi and z.
def cosine(k):
    return {k:Fraction(1,2),tuple(-v for v in k):Fraction(1,2)}


def combine(*terms):
    return coeffs((k,w*u) for w,f in terms for k,u in f.items())


unit = {(0,0,0):1}
f = combine((5,unit),(-4,cosine((0,0,1))))
g = combine((3,unit),(-2,cosine((1,0,0))),(-2,cosine((0,1,0))),
            (2,cosine((1,-1,0))))
rhs = [(15,unit), (10,cosine((1,-1,0))),(-10,cosine((1,0,0))),
       (-10,cosine((0,1,0))),(-12,cosine((0,0,1)))]
for e in (-1,1):
    rhs += [(4,cosine((e,0,1))), (4,cosine((0,e,1))),(-4,cosine((e,-e,1)))]
assert mul(f,g)==combine(*rhs)

# A marked unassigned prime, tested with nonuniform exact integer weights.
marked = 0
for k in range(9):
    weights = [2*j+3 for j in range(k)]
    direct = Counter()
    for state in product(range(3), repeat=k):
        p = (state.count(1),state.count(2))
        direct[p] += (-1)**sum(p)*sum(w for w,j in zip(weights,state) if j==0)
        marked += 1
    z = Counter()
    for i,w in enumerate(weights):
        a = {(0,0):w}
        for j in range(k):
            if i!=j:
                a = mul(a,{(0,0):1,(1,0):-1,(0,1):-1})
        z.update(a)
    assert coeffs(z.items())==coeffs(direct.items())

assert Fraction(1,6)-Fraction(1,16)-Fraction(125,1536) == Fraction(35,1536)
assert 33-5 == 33-1-3-1 == 28
print("PASS:", gcd_checks, "gcd identities;", slots, "signed coefficient tests;",
      exceptional, "maximal cases;", len(mul(f,g)), "Laurent coefficients;",
      marked, "marked assignments")

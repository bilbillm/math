"""Finite exact checks for ThreeGcd-66. No analytic estimates are proved."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path


EXPECTED = "2e624ec8f7d442bfc77013b2063e5cd583de6969ba33e1a657294934907118f5"
assert sha256(Path(__file__).with_name("ThreeGcd-66.md").read_bytes()).hexdigest() == EXPECTED


def check_sieve():
    limit = 30
    div = {k: [i for i in range(1, k+1) if k%i == 0] for k in range(1, limit+1)}
    mu = {1: 1}
    for j in range(2, limit+1):
        mu[j] = -sum(mu[k] for k in div[j] if k < j)
    total = 0
    for a in div:
        for b in div:
            for n in div:
                c = Counter()
                for w in div[gcd(a, b)]:
                    for g in div[gcd(a, n)]:
                        for h in div[gcd(b, n)]:
                            for r in div[w]:
                                for d in div[g]:
                                    for e in div[h]:
                                        c[r, d, e] += mu[w//r]*mu[g//d]*mu[h//e]
                exact = gcd(a,b), gcd(a,n), gcd(b,n)
                assert {k:v for k,v in c.items() if v} == {exact:1}
                if n % exact[0] == 0:
                    assert exact[0] == gcd(*exact[1:])
                for (r,d,e) in c:
                    assert (a % lcm(r,d), b % lcm(r,e)) == (0,0)
                total += len(c)
    print("Class coefficients for (17):", total)


def check_local():
    def phi(p,j):
        return 1 if j==0 else (p-1)*p**(j-1)
    def ram(p,j,v):
        return phi(p,j) if j<=v else -p**v if j==v+1 else 0
    def weight(p,j,a,free):
        return 1 if j<=a else 0 if free or j>a+1 else Fraction(-1,p-1)
    cnt = 0
    for p in [2,3,5,7,11,13,17,19,23,29]:
        for v in range(9):
            for a in range(11):
                for b in range(11):
                    common = min(a,b) > v
                    mismatch = min(a,v) != min(b,v)
                    for free in [False, True]:
                        for other in [False, True]:
                            if not common and not (mismatch and not free and not other):
                                continue
                            val = sum(ram(p,j,v)*weight(p,j,a,free)*weight(p,j,b,other)
                                      for j in range(v+3))
                            assert val == 0
                            cnt += 1
    print("Local cancellations for (13), (16):", cnt)


def check_denominator_pairs():
    total = 0
    for s in range(1, 33):
        for q in range(1, 33):
            mult = Counter((a*q-b*s) % (s*q) for a in range(s) if gcd(a, s) == 1
                           for b in range(q) if gcd(b, q) == 1)
            d = gcd(s, q)
            for k, count in mult.items():
                assert k % d == 0 and count <= d
                if k == 0:
                    assert s == q
                total += 1
    print("Distinct residue differences and multiplicities in Section 6:", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_sieve()
    check_local()
    check_denominator_pairs()
    assert Fraction(127, 256)+Fraction(1, 2) == Fraction(255, 256)

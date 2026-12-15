"""Exact finite diagnostics for the positive semiprime comparison.

Only Python's standard library is required. No infinite or analytic estimate
is inferred from these tests.
"""
from fractions import Fraction as F
from math import comb

J = 40
B = 160  # small residual product d; assume the Moebius cap is at least B
I = list(range(1, B + 1))
divs = [[]] + [[d for d in I if n % d == 0] for n in I]
unit = [0, 1] + [0] * (B - 1)
one = [0] + [1] * B
mu = unit[:]
for n in I[1:]:
    mu[n] = -sum(mu[d] for d in divs[n][:-1])


def conv(u, v):
    return [0] + [sum(u[d] * v[n // d] for d in divs[n]) for n in I]


M = [unit]
U = [unit]
for j in range(J):
    M.append(conv(M[-1], mu))
    U.append(conv(U[-1], one))
assert conv(mu, one) == unit


def valuation(x, p):
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j


# Test the log coefficients separately in each prime-valuation direction.
# A large-slot log is an independent formal coordinate.
admissible = [1, 3, 4, 5]
nlog = 0
for h in admissible:
    weights = {j: F((-1)**(j-1) * comb(J, j) * comb(j, h), j)
               for j in range(h, J + 1)}
    k = F((-1)**(h - 1), h)
    assert sum(weights.values()) == k
    assert sum(j * w for j, w in weights.items()) == 0
    for j in weights:
        assert conv(M[j], U[j - h]) == M[h]
    # Put a small logarithm on one of the j-h ordinary flat slots.
    plain = {j: conv(M[j], U[j - h - 1]) for j in weights if j > h}
    for p in (n for n in I if len(divs[n]) == 2):
        v = [0] + [valuation(n, p) for n in I]
        out = [F(0)] * (B + 1)
        for j, c in plain.items():
            a = conv(c, v)
            for n in I:
                out[n] += (j-h)*weights[j]*a[n]
        for n in I:
            assert out[n] == k * M[h][n] * v[n]
            nlog += 1
ncancel = 0
for r in (4, 5):
    sides = conv(M[1], M[r-1])
    for n in I:
        lhs = F((-1)**(r-1), r) * M[r][n]
        rhs = F((-1)**(r-2), r-1) * sides[n]
        assert lhs + F(r-1, r) * rhs == 0
        ncancel += 1


# Local Ramanujan factors in (2), directly by the prime-power formula.
def phi(p, j):
    return 1 if j == 0 else (p-1) * p**(j-1)


def hq(p, j, a):
    e = max(0, j-a)
    return F([1, -1][e], phi(p, e)) if e <= 1 else F(0)


def c_ram(p, j, n):
    if j <= n:
        return phi(p, j)
    return -p**n if j == n + 1 else 0


nlocal = 0
for p in (2, 3, 5, 7, 11, 37, 97):
    for a in range(5):
        for b in range(5):
            for n in range(7):
                v = [a, b, n]
                m = min(v)
                k = v.count(m)
                observed = sum(c_ram(p, j, n) * hq(p, j, a) * hq(p, j, b)
                               for j in range(max(v) + 4))
                expected = p**m * (1 + F((-1)**k, (p-1)**(k-1)))
                assert observed == expected
                if min(a, b) != min(a, n) or min(a, b) != min(b, n):
                    assert observed == 0
                nlocal += 1


# Vertex checks for the affine margins in the five-block argument.
# u,w>=0, u+w<=1/20, -4w/3<=d<=0. For the two z*-4a
# estimates use their piecewise upper bounds independently.
nmargin = 0
for u, w in [(F(0), F(0)), (F(1, 20), F(0)), (F(0), F(1, 20))]:
    for d in (F(0), -4*w/3):
        a, g, twice_v = F(2, 5) + d, F(4, 5) - w, F(1, 5) + w
        H, z = 4*u + w, F(6, 5) + 6*u + 3*w
        assert 2*a < 1-u and 2*(1-a) < 2-a < 2*(1-u)
        assert a - twice_v - 2*u >= F(1, 12)
        assert a - 3*u - w > 0 and H + u < a
        assert H <= F(1, 5) - 3*w and z <= F(3, 2) - 3*w
        assert -F(2, 5) + 6*u + 19*w/3 < 0
        assert -F(2, 5) + 2*u + 3*w < 0
        assert 2*H + F(3, 5) - g - a < 0 and 2*H - d - g < 0
        assert z - F(6, 5) - a <= -F(1, 30)
        assert H-g/2+F(3, 20) <= -F(1, 20) - 5*w/2
        final = -F(4, 5) + 16*u + 61*w/6
        assert final <= -35*w/6
        assert (final == 0) == (u == F(1, 20) and w == 0)
        nmargin += 1
print("PASS:", nlog, "formal log coordinates;", ncancel, "signed cancellations;",
      nlocal, "Euler factors;", nmargin, "affine vertex cases")

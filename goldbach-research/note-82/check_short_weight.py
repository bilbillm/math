"""Finite corroboration for ShortWeight 82r1. Not an analytic proof."""
from fractions import Fraction
from itertools import product
from math import gcd

# Equation (12) extended to positive d. Integers in units of 1/3000.
grid = positive = endpoint = 0
for w in range(0, 151, 5):
    for c in range(0, 5*w//7+1, 5):
        for u in range(c, 151-w, 5):
            for sigma in range(0, u+1, 5):
                for jump in range(5*c-4*w, w-2*c+1, 5):
                    # Triple every parameter to include all third-grid endpoints.
                    d, a, b = jump, 3600+jump, 14400-jump
                    g, nu = 7200-3*w, 10800+3*w
                    lam = max(0, 2*d+3*w-6*sigma)
                    # Upper bounds obtained at e_0=pi_0=xi=0.
                    H = 6*(u+sigma)+lam
                    z = nu+6*u+12*sigma+2*lam
                    assert 2*a < 9000-3*u and 2*(9000-a) < b < 2*(9000-3*u)
                    assert a-(1800+3*w)-6*u >= 750
                    assert a-6*u-lam > 3*sigma and H+3*sigma < a
                    assert H <= 1800-7*w and z <= 13500-5*w
                    assert z < min(4*a, b)
                    assert z-(9000-3*u) <= 4950 and 2*z-18000-a <= 5400
                    assert 2*H+5400-g-a < 0 and 2*H+max(-d, 0)-g < 0
                    assert z-10800-a <= -300
                    assert 2*H-g+2700 <= -900
                    loss2 = 2*H-g+4*z-36000-4*a
                    assert loss2 <= -15*w
                    if loss2 == 0:
                        assert (w, c, u, sigma, d) == (0, 0, 150, 150, 0)
                        endpoint += 1
                    grid += 1
                    positive += (d > 0)
assert positive and endpoint == 1

# Section 5: orthogonality times the hybrid mean including A'.
local = 0
for s, G, A, T, factor in product(range(1, 41), range(1, 41),
                                  range(1, 11), range(1, 11), (1, 2, 7)):
    sp = s//gcd(s, G)
    # Y'=A*factor and Y_1=G*Y', with M'=A for the larger RHS test.
    lhs = (s//sp)*factor*(A+sp*T)*A
    assert lhs == (s//sp)*(A*factor)*(A+sp*T)
    assert lhs <= G*(A*factor)*(A+s*T)
    local += 1

# Factor the label gcd in the lift, also allowing composite and equal labels.
crt = 0
for s, t in product(range(2, 34), repeat=2):
    d = gcd(s, t)
    a, b = s//d, t//d
    residues = {(j % a, j % b): j for j in range(a*b)}
    assert len(residues) == a*b
    for c, i, j in product(range(7), range(a), range(b)):
        z = (c + 7*residues[i, j])  # lift has denominator 7ab
        assert (z-(c+7*i)) % (7*a) == (z-(c+7*j)) % (7*b) == 0
        crt += 1

# Compare local Ramanujan expansion with the formula in (1) for all valuations.
def cpower(p, j, v):
    if j == 0:
        return 1
    if j > v+1:
        return 0
    if j == v+1:
        return -p**v
    return (p-1)*p**(j-1)

def h(p, j, a):
    return 1 if j <= a else Fraction(-1, p-1) if j == a+1 else 0

euler = 0
for p in (2, 3, 5, 7, 11, 13, 17, 19):
    for a, b, v in product(range(12), repeat=3):
        x = sum(cpower(p, j, v)*h(p, j, a)*h(p, j, b) for j in range(14))
        g = min(a, b)
        y = 0
        if min(a, v) == min(b, v) == g:
            y = p**g * (Fraction(p, p-1) if a+b+v > 3*g
                        else 1-Fraction(1, (p-1)**2))
        assert x == y
        euler += 1
print("exponent grid:", grid, "positive d:", positive, "endpoint:", endpoint)
print("hybrid:", local, "integer CRT lifts:", crt, "Euler factors:", euler)

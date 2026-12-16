"""Finite checks for Progressions. Not a proof of analytic estimates."""
from itertools import product
from math import gcd

# A primitive plane normal and two prime labels in (18).
primes = (5, 7, 11, 13, 17, 19)
plane = 0
for p, r in product(primes, repeat=2):
    if p == r:
        continue
    for z in range(1, 87):
        for x, y in product(range(z), repeat=2):
            if (p*x-r*y) % z or gcd(z, x, y) != 1:
                continue
            assert r % gcd(z, x) == p % gcd(z, y) == 0
            plane += 1

# The two lifts in (22). Use rational centers c/43 and work
# with the residue K at each prime, including zero.
crt = 0
for p, r in product(primes, repeat=2):
    if p == r:
        continue
    residues = {(j % p, j % r): j for j in range(p*r)}
    assert len(residues) == p*r
    for c, x, y in product(range(43), range(p), range(r)):
        K = residues[x, y]
        a = c+43*K  # numerator at denominator 43*p*r
        assert (a-c-43*x) % (43*p) == (a-c-43*y) % (43*r) == 0
        crt += 1

# Exponents in thousandths (exact arithmetic), section 6.
rank = 0
for v in range(0, 126, 5):
    rho, g, nu = 750+4*v, 1000-2*v, 1000+2*v
    for t in range(5, rho+1, 5):
        Y, a = 2000-t, 500
        target = 2*rho+2*a-nu-t
        assert target == rho-t+750+2*v
        assert 2*(rho-t)+t-500 < target  # rank three
        # rank one, written with 2Z denoting twice the log exponent
        twice_Z = a+Y
        assert twice_Z <= 2*Y and twice_Z-Y == a
        assert 2*(rho-t+a-g)+twice_Z == 2*target-t
        # rank two; K at and beyond its minimum
        for K in (max(0, t-500), max(0, t-500)+30):
            Z = 2*a-K
            assert 2*Z-Y <= a and Z <= Y
            assert rho-t+a+K+Z-g == target-250
        rank += 1

# Graph margins, (19)-(21), (23)-(27). Check all combinations on
# this finite test grid, including tuples not realized by a graph.
def check_graph(b, t, h, k, sigma, tau, f, pi, xi):
    a, rho = 400, 1150
    i = rho+b-sigma-k
    n = 1200-2*sigma-h-f
    m0 = 2*i-n-2*b
    assert m0 == 1100-2*k+h+f
    m = m0+2*pi+xi
    if b == a:
        l1 = 2*i-rho+t
        l2 = 2*l1-(a-pi+n)
        assert l2 == 2300-2*sigma-4*k+2*t+h+f+pi
        lam = max(0, t-2*sigma-h-f-pi)
        assert lam <= t-h
        np = n
        e = n+800-pi-xi+lam
        H = 100+2*sigma+6*k-4*t-2*h-2*f-3*pi-xi+lam
        z = 1300+4*sigma+10*k-8*t-3*h-3*f-4*pi-xi+2*lam
    else:
        assert t == h == k == 0 and b == 500
        l1 = i+a-tau
        l2 = 2*l1-(a+n)
        assert l2 == 2500-2*tau+f
        np = 1200-2*tau
        e = 2300-4*tau-pi-xi
        H, z = 200-f-pi-xi, 1500-f-xi
    assert np+2*b-pi-xi+max(0, np-(2000-t-b-a)-pi) <= e
    assert l2-l1 > 50 and l2-e >= 200
    assert 2*a-H == 2*l2-e-m0-2*b
    assert m+2*H == z <= 1500-t and H <= 200
    A = 2000+b-t
    cap = 1500-t
    assert max(2*cap-A, cap+t-950) <= 600
    assert 4*a-z >= 100+t and z+2*a-A < 0
    assert 2*H+600-800-a <= -200 and 2*H-800 <= -400
    assert 2*(cap-a)-A <= -200
    assert 4*(H-a)+2*cap-A <= -200
    assert H-a+2*cap-a-A <= (-t if b == a else -100) < 0

graph = 0
for t in range(50, 1151, 50):
    for h in range(0, t+1, 50):
        for k in range(0, h+1, 50):
            for sigma, f, pi, xi in product((0, 25, 50), (0, 25), (0, 20), (0, 30)):
                check_graph(400, t, h, k, sigma, sigma, f, pi, xi)
                graph += 1
for args in product((0, 25, 50), repeat=5):
    check_graph(500, 0, 0, 0, *args)
    graph += 1
print('primitive plane:', plane, 'CRT lifts:', crt, 'rank grid:', rank, 'graph grid:', graph)

"""Finite checks of ProgressionLength 83. Not the analytic proof."""
from math import gcd
from fractions import Fraction
from itertools import product

# Section 5: aliases in (17)-(19), using exact points j/N.
# z=x'-x''; assume ||d z|| <= 1/Y, ||m z|| <= 2 M/N, m=M.
# Y=N/d, so dM+2Md<N implies cross multiplication.
N = 5256
aliases = 0
for d, m in product(range(1, 29), range(1, 41)):
    assert 3*d*m < N
    r = gcd(d, m)
    for j in range(N):
        u, v = (d*j+N//2)//N, (m*j+N//2)//N
        if abs(d*j-u*N) <= d and abs(m*j-v*N) <= 2*m:
            assert m*u == d*v
            assert (r*v) % m == 0
            assert abs(r*j - (r*v//m)*N) <= 2*r
            aliases += 1

# Primitive normals in (20) force b | p' for actual collisions,
# and b | p'_0 after removing a common line factor.
normals = 0
for q, h1, h2 in product(range(1, 34), range(-12, 13), range(-12, 13)):
    b = gcd(q, h1)
    if gcd(b, h2) != 1:
        continue
    for p, a in product(range(1, 17), repeat=2):
        j, rem = divmod(p*h1-a*h2, q)
        if rem == 0:
            assert a % b == 0
            assert (a//gcd(gcd(p, a), j)) % b == 0
            normals += 1

# Check substitutions in (20)-(22) after dividing out N X_0.
# In rank one D=P/K, Z^2=P^2 Bc/K. Rank two D=P, Z=P^2/K.
counts = 0
for P, Bc, r in product(range(1, 21), range(1, 21), range(1, 10)):
    Y = P*Bc
    M = r*P
    for K in (max(1, (P*P+Bc-1)//Bc), P*P, 2*P*P):
        Zsq = Fraction(P*P*Bc, K)
        D = Fraction(P, K)
        assert Zsq/Y == D
        rank1sq = (Fraction(r*K, M*M)*D)**2 * Zsq
        assert rank1sq == Fraction(Y, M*r*K)
        Z = Fraction(P*P, K)
        assert Z*Z/Y == Fraction(P**3, Bc*K*K) <= P
        assert Fraction(r*K*P, M*M)*Z == Fraction(M, r*r)
        counts += 1

# Progressions after projection to ell | n, including nonunit d.
projections = 0
for d, ell, n0, L in product(range(1, 41), range(1, 41), range(12),
                              (1, 2, 3, 17, 35, 90)):
    g = gcd(d, ell)
    image = [n//ell for n in range(n0, n0+d*L, d) if n % ell == 0]
    assert ell*len(image) <= ell + L*g
    assert all(y-x == d//g for x, y in zip(image, image[1:]))
    projections += 1

assert Fraction(7, 3) == Fraction(15, 8) + Fraction(11, 24)
assert Fraction(7, 3) == Fraction(19, 10) + Fraction(13, 30)
assert Fraction(19, 8) == Fraction(19, 10) + Fraction(19, 40)
print("aliases:", aliases, "primitive normals:", normals)
print("rank substitutions:", counts, "progression projections:", projections)

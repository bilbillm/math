"""Optional finite illustrations, not a proof of the general statements.
Python 3 standard library; exact integers and fractions only.
"""
from fractions import Fraction
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Please use standard Python without -O or PYTHONOPTIMIZE.")


def profiles(k, r):
    """Return f,g,Q,P as in Sections 2-3; no floating point."""
    x = 1 - 2*r
    T0, T, S0, S = 1, x, 0, 1
    for _ in range(1, k):
        T0, T = T, 2*x*T-T0
        S0, S = S, 2*x*S-S0
    b, c = 1+4*k, 2*k*(2*k+1)
    f, g = T-2*r*S, T+2*(1-r)*S
    Q, P = T*(1-2*c*r)+2*r*S*(b-2*c*r), -2*(1-r)*S*(1-2*c*r)+T*(b-2*c*r)
    return f, g, Q, P


def H(n, z):
    h = sum(comb(n-1-j, 2)*z**j for j in range(n-2))
    B = 1+n*(z-1)+comb(n, 2)*(z-1)**2
    assert (z-1)**3*h == z**n-B
    return h


for k in range(1, 9):
    n = 2*k+1
    den = 64*k*k*(4*k*k-1)
    # Exclude z=1 in the quotient computation. z and 1/z are rational.
    for j in range(2, 4*n+3):
        z = Fraction(j)
        r = (2-z-1/z)/4
        f, g, Q, P = profiles(k, r)
        assert (1-r)*f*f+r*g*g == 1
        assert (1-r)*Q*Q+r*P*P == 1+r*r*(den//4)
        W, V = (f-Q)/(r*r), (g-P)/r
        L = V*V+r*(1-r)*W*W
        assert L == 64*H(n, z)*H(n, 1/z)
    print("profiles and Taylor identity:", "k =", k, "shift = 1/"+str(den))


for x, y in product(range(-2, 3), repeat=2):
    rhs = (1-x-y)*(1-4*x-4*y)**2+x*(3-4*x+12*y)**2+y*(3-4*y+12*x)**2
    assert rhs == 1+192*x*y
print("cubic triangle identity: 25 exact grid values")


directions = ((1, 0), (-1, 0), (0, 1), (0, -1))


def norm2(a, b):
    # (a,b) stores the plane vector (a,b*sqrt(15)).
    return a*a+15*b*b


for k in (1, 2):
    count = 0
    for xs in product(range(-k-1, k+1), repeat=4):
        r = sum(xs)
        X, Y = xs[0]-xs[1], xs[2]-xs[3]
        Z2 = X*X+Y*Y
        f, g, Q, P = profiles(k, r)
        if k == 1:
            W, V = 0, -8
            A1, A2, J1, J2 = -8, 0, 0, 0
        else:
            W, V = -80, 112*r-80
            A1, A2, J1, J2 = 72*r-80, 8*r, -40, 8
        assert f-Q == r*r*W and g-P == r*V
        assert A1-V == r*J1 and A2 == r*J2
        assert norm2(A1, A2) == V*V+r*(1-r)*W*W
        s = (1-r)*(Q+Z2*W)**2
        for xi, (u, v) in zip(xs, directions):
            dot, wedge = u*X+v*Y, u*Y-v*X
            G2 = norm2(P+dot*A1-Z2*J1, dot*A2-Z2*J2)
            H2 = wedge*wedge*norm2(A1, A2)
            s += xi*(G2+H2)
        assert s == 1+(r*r-Z2)*16*k*k*(4*k*k-1)
        count += 1
    print("four-vector identity:", "k =", k, "exact grid values =", count)
print("PASS optional finite illustrations")


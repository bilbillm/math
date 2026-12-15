"""Finite sanity checks for Note 64r1; no proof of the analytic estimates."""
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path

EXPECTED = "2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f"
assert sha256(Path(__file__).with_name("ScaleMoment-64r1.md").read_bytes()).hexdigest() == EXPECTED


def check_frequencies():
    # In (9) multiplication by g places the unit u modulo d=s/g at frequency gu mod s.
    # The q below is the reduced denominator of r/s, even for non-units r.
    tests = 0
    for s in range(1, 161):
        owner = {}
        for g in range(1, s+1):
            if s % g:
                continue
            d = s//g
            for u in range(d):
                if gcd(u, d) == 1:
                    f = (g*u) % s
                    assert gcd(f, s) == g and f not in owner
                    owner[f] = g
        assert set(owner) == set(range(s))
        for a in range(1, 2*s+1):
            d = s//gcd(a, s)
            for r in range(s):
                q = s//gcd(r, s)
                assert q//gcd(q, a) == d//gcd(d, r)
                tests += 1
    print("Frequency partitions for 160 moduli; reduced denominators:", tests)


def check_scales():
    # Logarithms to base Q=sqrt(N), ignoring logarithmic factors.
    # a,p,t,v are the exponents of A,P,T_0,V_0; v is taken at its cap.
    cases = 0
    for ai in range(12, 17):
        a = F(ai, 24)
        for pi in range(ai, 49-ai):
            p = F(pi, 24)
            for ti in range(ai+1):
                t = F(ti, 192)
                v = a/4 - 2*t
                assert v >= 0 and F(1, 4) + a/8 <= F(1, 3)
                h = F(3, 2) - a/4 + 2*t
                assert 2*h >= 2*t+2*a+p
                target = 5-a/2
                assert max(4+p/2, 3+p+2*v, 4+4*t+4*v) <= target
                cases += 1
    paired = [F(5, 2) - F(i+j, 192) for i in range(12, 17) for j in range(12, 17)]
    assert min(paired) == F(7, 3) and max(paired) == F(19, 8)
    assert 2*F(1, 8) == F(1, 4)
    print("Rank exponent grid:", cases, "cases; dyadic-pair endpoints:", min(paired), max(paired))


def check_pairing():
    # A small exact model of the GLOBAL duality and the mixed translation
    # overlap in section 6. Multiply by the squared normalization, avoiding roots.
    cases = 0
    for k in range(1, 9):
        weights = {}
        for n in range(3, 2*k+4):
            for i in range(0, k, 2):
                for j in range(k):
                    weights[n, i, j] = (i-n)*(j+3) + k
        norm2 = sum(w*w for w in weights.values())
        assert norm2 > 0
        assert sum(F(w*w, norm2) for w in weights.values()) == 1
        # f_n is constant on blocks of width 2 and height 1, zero elsewhere.
        for hx, hy in [(1, 1), (3, 2), (k, 1)]:
            lhs = 0
            for n in range(3, 2*k+4):
                def val(x, y):
                    return weights.get((n, 2*(x//2), y), 0)
                for x in range(-hx, k+1):
                    for y in range(-hy, k):
                        lhs += (val(x+hx, y+hy)-val(x+hx, y)-val(x, y+hy)+val(x, y))**2
            # At most 4 active block differences per grid point.
            assert lhs <= 4 * 2*min(hx, 2) * 2*min(hy, 1) * norm2
            cases += 1
    print("Globally normalized mixed-difference examples:", cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_frequencies()
    check_scales()
    check_pairing()

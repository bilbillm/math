"""Finite arithmetic checks for Note 85r1, not a proof of any limiting bound."""
from collections import Counter
from math import gcd, lcm

# Exact integer hundredths in base Q. The upper expressions in (21)
# are multiplied by four to keep integers throughout.
graphs = equality = 0
for b in (40, 50):
    for tau in (range(6) if b == 40 else [5]):
        for f in range(11):
            for beta in ([0] if b == 40 else range(11-f)):
                for pi in range(11):
                    for xi in range(11):
                        for sigma in ([tau] if b == 40 else range(0, 46, 3)):
                            i = 115 + b - sigma
                            n = 120 - 2*sigma - f
                            m0 = 2*i - n - 2*b
                            assert m0 == 110+f
                            B = max(beta, pi+xi)
                            l1 = i + 40 - tau
                            l2 = 2*l1 - 40 - n
                            assert l2 == 150+2*b-2*tau+f
                            assert l2-l1 > sigma
                            e = 120 - 2*tau + 2*b - B
                            assert l2-e == 30+f+B > tau
                            H = 80 - (2*l2-e-m0-2*b)
                            z = m0 + 2*pi + xi + 2*H
                            assert H == 10+2*tau-f-B
                            assert z == 130 + 4*tau-f+2*pi+xi-2*B <= 150
                            g, A = 80-beta, 200+b-beta
                            assert 2*H+60-g-40 < 0 and 2*H-g < 0
                            loss1 = 4*H - 2*g + 2*z - A
                            loss2 = 4*H - 2*g + 8*z - 160 - 4*A
                            if b == 50:
                                assert loss1 <= -30-beta
                                assert loss2 <= -40+2*beta < 0
                            else:
                                assert loss1 <= -20
                                assert loss2 <= 0
                                if loss2 == 0:
                                    assert (H,z,tau,f,pi,xi) == (20,150,5,0,0,0)
                                    equality += 1
                            graphs += 1
assert equality == 1

# Cross-graph, inverse kernel and rank checks, again in hundredths.
assert 80+80+70 - max(80+140-150,40+70) == 120
assert 120+70+50 == 240 > 120+115
assert 2*240-120-150 == 210
for b in range(5,51):
    rank1 = 115+b+(b+75)+(50-b)-80
    rank2 = 115+b+2*b+(50-b)-80
    assert rank1 == 160+b and rank2 == 85+2*b
    assert (max(rank1, rank2) >= 210) == (b == 50)

# A Bezout choice with k1 a unit modulo r, and all fibers used in (16).
cases = tests = 0
for a1 in range(1,10):
    for a2 in range(1,10):
        if gcd(a1,a2) != 1:
            continue
        for r in range(1,10):
            k1 = next(k for k in range(1, r*a2+1)
                      if (a1*k-1) % a2 == 0 and gcd(k,r)==1)
            k2 = (a1*k1-1)//a2
            assert a1*k1-a2*k2 == 1
            for q in range(1,22):
                D = lcm(q//gcd(q,a2),r)
                # Scale the projected rational by qr.
                c = Counter((a2*u*r+k1*h*q) % (q*r)
                            for u in range(q) for h in range(r))
                assert set(c) == set(range(0,q*r,q*r//D))
                assert set(c.values()) == {q*r//D}
                cases += 1
                tests += q*r
print('Graph checks:', graphs, 'Case I equalities:', equality)
print('Rational lifts:', cases, 'Residue pairs:', tests)

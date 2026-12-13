"""Reproducible checks for A137644 and long-jump generalizations.
Python 3.10+, SymPy 1.14.0. No network/files. Run without -O.
This is not a Lean proof. The lower bound is proved in the accompanying note.
"""
from functools import reduce
from math import comb
import sympy as s
from sympy.polys.matrices import DomainMatrix

n, t, x, q = s.symbols("n t x q")


def relation(D):
    """Produce a symbolic polynomial recurrence, not a fit to sample values."""
    e = int(D.subs(t, -1) != 0)
    P = s.cancel(t * D / (1 + t)**(1-e))
    d = s.degree(P, t)
    S = s.sqf_part(P, t)
    r = s.degree(S, t)
    V = s.cancel(S * P.diff(t) / P)
    J = (1+t)*S
    K = (1+t)*(S.diff(t) - (n+r+1)*V) + e*(n+1)*S
    V1 = [(1+t)**(e*j) * P**(r-j) for j in range(r+1)]
    V2 = [J * (t**i).diff(t) + K * t**i for i in range(r*(d-1)+1)]
    rows = []
    for expr in V1 + V2:
        p = s.Poly(expr, t)
        assert p.degree() <= d*r
        rows.append([p.nth(k) for k in range(d*r+1)])
    M = s.Matrix(rows).T
    assert M.cols == M.rows+1
    base = DomainMatrix.from_Matrix(M).nullspace().to_Matrix()
    assert base.rows >= 1
    u = list(base.row(0))
    g = reduce(s.gcd, u)
    u = [s.cancel(z/g) for z in u]
    assert all(z.is_polynomial(n) for z in u)
    assert all(s.expand(z) == 0 for z in M*s.Matrix(u))
    p = [s.factor(z) for z in u[:r+1]]
    assert p[0] != 0 and p[-1] != 0
    g = reduce(s.gcd, p)
    return [s.factor(s.cancel(z/g)) for z in p]


def direct(D, N):
    # Last-step recurrence for weighted lattice paths (no generating function).
    steps = [(j, -D.expand().coeff(t,j)) for j in range(1, s.degree(D,t)+1)]
    prev = [0]*(N+1)
    diag = []
    for i in range(N+1):
        cur = []
        for j in range(N+1):
            z = int(i == j == 0) + prev[j] + (prev[j-1] if j else 0)
            z += sum(w*cur[j-k] for k,w in steps if j >= k)
            cur.append(z)
        diag.append(cur[i])
        prev = cur
    return diag


def main():
    if not __debug__:
        raise RuntimeError("Require assertions; run without -O.")
    rows = [(f"m={m},q={w}", 1-t-w*t**m, m+1-int(m%2 == 0 and w == 2))
            for m,w in [(2,1),(2,2),(2,3),(3,2),(4,2),(4,1),(5,1)]]
    rows += [("q=0",1-t,2),("repeated",(1-5*t)*(1+2*t)**2,3)]
    for name,D,r in rows:
        p = relation(D)
        assert len(p) == r+1
        a = direct(D, 60)
        for h in range(61-r):
            assert sum(c.subs(n,h)*a[h+j] for j,c in enumerate(p)) == 0
        print(f"{name}: order={r}, symbolic identity OK, n=0..{60-r} OK")
        if name in ("m=2,q=1","m=2,q=2"):
            print("  forward coefficients:",p)
        if name == "m=2,q=1":
            assert a == [sum(comb(j+k,k)*comb(j+k,j-k) for k in range(j+1))
                         for j in range(61)]
            u = n+3
            J = [-2*(u-2)*(2*u-3)*(70*u-43),
                 4*(u-1)*(70*u**2-183*u+122),
                 -24*(u-1)*(105*u**2-222*u+86),
                 5*u*(u-1)*(70*u-113)]
            assert s.gcd_list(J).is_number
            assert all(s.expand(z*J[0]-y*p[0]) == 0 for z,y in zip(p,J))
            print("  jOEIS recurrence matches, coefficient gcd constant")
    C = s.discriminant(t*(1-t-q*t*t)-x*(1+t),t)
    assert s.expand(s.discriminant(C,x) - 16*(q-2)*(27*q*q+9*q-1)**3) == 0
    print("m=2: discriminant in x =",s.factor(s.discriminant(C,x)))
    Q = (s.sqrt(21)-3)/18
    assert s.simplify((27*q*q+9*q-1).subs(q,Q)) == 0
    assert s.degree(s.gcd(C.subs(q,Q), C.diff(x).subs(q,Q),extension=s.sqrt(21)),x) == 1
    print("m=2,q=(sqrt(21)-3)/18: a double root in the critical-value polynomial")


if __name__ == "__main__":
    main()

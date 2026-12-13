"""Optional: derive the degree-five certificate by polynomial division.
Python with SymPy 1.14.0. Not imported by Lean. Run alongside audit.py.
"""
import sympy as sp
from audit import P, Q, H


def main():
    n, k = sp.symbols('n k')
    target = sp.expand(P(n, k))

    def T(q):
        return (n-k)*(n+k-3)**2*q.subs(k, k+1) - H(k)*q

    q = sp.Integer(0)
    for i in reversed(range(6)):
        # T(k^i) starts with -5 k^(i+3).
        residual = sp.expand(T(q)-target)
        qi = sp.factor(residual.coeff(k, i+3) / 5)
        print("k^%i:" % i, qi)
        q += qi*k**i
    if sp.expand(T(q)-target) != 0:
        raise ValueError("Nonzero low-degree residual")
    if sp.expand(q-Q(n,k)) != 0:
        raise ValueError("Certificate differs from audit.py")
    print("T(Q) - P = 0; Q agrees with audit.py.")


if __name__ == "__main__":
    main()


"""Prior-work cross-checks for A137644 (optional; SymPy 1.14.0).
All operations are in exact polynomial/rational-function rings.
No network or native Lean evaluation. The 2012 change of variables is
explained in section 5.1 of the note, and not imported into the Lean proof.
"""
import sympy as sp
from audit import coeff


def main():
    t, n = sp.symbols("t n")
    # Kruchinin, OEIS revision 12, March 2012: let t=U(x).
    x = t*(1-t-t**2)/(1+t)
    dx = sp.diff(x,t)

    def derivative(w):
        return sp.cancel(sp.diff(w,t)/dx)

    a = sp.cancel(derivative(t)/(1+t))
    e = ((45-314*x-36*x**2-28*x**3-8*x**4)*derivative(derivative(a))
         + (-496+72*x-146*x**2-28*x**3)*derivative(a)
         + (48-90*x-12*x**2)*a)
    if sp.cancel(e) != 0:
        raise ValueError("Kruchinin substitution failed")
    print("2012 GF: A(x(t)) =", a)
    print("2012 GF: differential equation residual = 0")

    # Last row of jOEIS multiplies a(n); constant coefficient first.
    rows = [[0,565,-915,350],[2064,-7392,7848,-2520],
            [-488,1220,-1012,280],[516,-1442,1152,-280]]
    j = [sum(c*n**i for i,c in enumerate(row)) for row in rows]
    jm = [p.subs(n,n-1) for p in j]
    print("2025 jOEIS coefficients (current term first):")
    for p in j:
        print("  ",sp.factor(p))
    r = [sp.expand(9*p+2*q-(70*n-113)*m)
         for p,q,m in zip(j+[0],[0]+jm,coeff(n))]
    if r != [0]*5:
        raise ValueError("Operator identity failed")
    print("9 J(n) + 2 J(n-1) - (70n-113) M(n) coefficient list:",r)


if __name__ == "__main__":
    main()

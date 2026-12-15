#!/usr/bin/env python3
"""Verify the corner identity and Sylvester signs, exactly over Q(sqrt(2)).
Python 3.10+ standard library only. Run: python3 check.py
"""
from fractions import Fraction as F
from pathlib import Path
import json


class K:
    """a + b sqrt(2)."""
    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)
    def __bool__(self):
        return bool(self.a or self.b)
    def __add__(self, z):
        if not isinstance(z, K):
            if not isinstance(z, (int, F)):
                return NotImplemented
            z = K(z)
        return K(self.a + z.a, self.b + z.b)
    __radd__ = __add__
    def __neg__(self):
        return K(-self.a, -self.b)
    def __sub__(self, z):
        return self + (-z)
    def __rsub__(self, z):
        return z + (-self)
    def __mul__(self, z):
        if not isinstance(z, K):
            if not isinstance(z, (int, F)):
                return NotImplemented
            z = K(z)
        return K(self.a*z.a + 2*self.b*z.b, self.a*z.b + self.b*z.a)
    __rmul__ = __mul__
    def __truediv__(self, z):
        if not isinstance(z, K):
            z = K(z)
        w = self * K(z.a, -z.b)
        u = z.a*z.a - 2*z.b*z.b
        return K(w.a/u, w.b/u)
    def positive(self):
        if self.a >= 0 and self.b >= 0:
            return bool(self)
        if self.a <= 0 and self.b <= 0:
            return False
        return (self.a*self.a > 2*self.b*self.b) == (self.a > 0)


class L(dict):
    """Laurent polynomials in independent x,y,C(x),C(y),H(x),H(y)."""
    def __add__(self, z):
        if not isinstance(z, L):
            z = atom() * z
        out = L(self)
        for m, c in z.items():
            out[m] = out.get(m, K()) + c
        return out
    __radd__ = __add__
    def __neg__(self):
        return L({m: -c for m, c in self.items()})
    def __sub__(self, z):
        return self + (-z)
    def __rsub__(self, z):
        return z + (-self)
    def __mul__(self, z):
        if not isinstance(z, L):
            return L({m: c*z for m, c in self.items()})
        out = L()
        for m, a in self.items():
            for n, b in z.items():
                t = tuple(i+j for i, j in zip(m, n))
                out[t] = out.get(t, K()) + a*b
        return out
    __rmul__ = __mul__
    def __pow__(self, n):
        if n != 2:
            raise ValueError("only squaring used")
        return self*self
    def sw(self):
        return L({(j,i,l,k,n,m): v for (i,j,k,l,m,n),v in self.items()})


def atom(i=0, j=0, k=0, l=0, m=0, n=0):
    return L({(i,j,k,l,m,n): K(1)})


def data():
    x, xi, C, H = atom(i=1), atom(i=-1), atom(k=1), atom(m=1)
    y, D, I = x.sw(), C.sw(), H.sw()
    t = x**2 - y**2
    U = C**2 + (x*H)**2
    J = [H, xi*(H-C)]
    for i in (1, 2, 3):
        J.append((2*i+1)*xi*J[-1] - J[-2])
    P = xi*J[1]
    Q = P.sw()
    d, b = K(6,-4), K(-4,3)
    A = d*C*D - (d/2)*(x**2 + y**2)*H*I + 3*t**2*P*Q
    B = x*(b*(H*D + C*I) + 3*t*(H-(d+b)*P)*Q)
    E = [C-H, J[2], J[4]]
    O = [x*H, J[1], J[3]]
    Z = [B, t*O[0]*(E[1]+E[2]).sw()]
    for i in (1, 2):
        Z.append(t*(O[i]*E[0].sw() + (-1)**(i+1)*O[0]*E[1].sw()))
        Z += [t*O[i]*u.sw() for u in E[1:]]

    def wedge(R):
        return [t*(R[i]*R[j].sw() - R[j]*R[i].sw())
                for i, j in [(1,0), (2,0), (2,1)]]

    def gram(v, pair=False, multiplier=None):
        def entry(u,w):
            z = u*w
            if multiplier is not None:
                z = z*multiplier
            return z + z.sw() if pair else z
        return [[entry(u,w) for w in v] for u in v]

    blocks = {'main00': gram([A] + wedge(E)),
              'main10': gram(Z, True),
              'main11': gram(wedge(O))}
    M = F(1,2)*(U + C*H) - H**2 - 5*J[2]**2 - 9*J[4]**2
    N = F(1,2)*(U - C*H) - 3*J[1]**2 - 7*J[3]**2
    even, odd = [M, M+N+9*J[4]**2], [N, M+N]
    for i,u in enumerate(even):
        blocks['EO'+str(i)] = gram([t*v.sw() for v in O[1:]], True, u)
        for j,v in enumerate(odd):
            if (i,j) != (0,0):
                w = t**2*u*v.sw()
                blocks['EO'+str(i)+str(j)] = [[w+w.sw()]]
    for j,v in enumerate(odd):
        blocks['OE'+str(j)] = gram([t*u.sw() for u in E[1:]], True, v)
    target = (d*d+t**2)*U*U.sw()
    return blocks,target


def triangular(B):
    for i in range(len(B)):
        for j in range(i+1):
            yield i, j, B[i][j] * (1 if i == j else 2)


def check():
    src = json.loads(Path(__file__).with_name('gram.json').read_text())
    blocks, target = data()
    if src.keys() != blocks.keys():
        raise ValueError("block names")
    total = L()
    count = 0
    for name, B in blocks.items():
        n = len(B)
        if len(src[name]) != n*(n+1)//2:
            raise ValueError("incorrect matrix size")
        A = [[K() for j in range(n)] for i in range(n)]
        for (i,j,P), (a,b) in zip(triangular(B), src[name]):
            c = K(a,b)
            total = total + c*P
            A[i][j] = A[j][i] = c
            count += 1
        # Symmetric elimination: pivots are ratios of successive leading minors.
        for i in range(n):
            if not A[i][i].positive():
                raise ArithmeticError((name, "nonpositive pivot", i))
            for j in range(i+1, n):
                for k in range(i+1, n):
                    A[j][k] = A[j][k] - A[j][i]*A[i][k]/A[i][i]
        print(name, "positive definite, dimension", n)
    delta = total - target
    if any(delta.values()):
        raise ArithmeticError("nonzero Laurent coefficient")
    print("PASS:", count, "upper/lower triangular entries;", len(delta),
          "Laurent monomials checked over Q(sqrt(2))")


if __name__ == '__main__':
    check()


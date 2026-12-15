"""Finite consistency checks only; not a proof of an asymptotic estimate."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O; assertions are the checks.")
folder = Path(__file__).resolve().parent.parent / "papers"
assert sha256((folder / "46-mertens-fourth.pdf").read_bytes()).hexdigest() == "1da1572be73c561999a97fdfef2879c820552e445e31d030499d6a8964df2a2f"
assert sha256((folder / "46-mertens-fourth.tex").read_bytes()).hexdigest() == "2db3eece28c3f985a61a1228421b15ba42d9c80d36173b2bb2dd200622bb8ead"
print("PASS: 46-mertens-fourth PDF and TeX fingerprints")

@lru_cache(maxsize=None)
def mu(x):
    t=1
    for q in range(2,x+1):
        if x%q:continue
        x//=q
        if x%q==0:return 0
        t=-t
    return t
@lru_cache(maxsize=None)
def c(q,x):
    return sum(d*mu(q//d) for d in range(1,q+1) if not q%d and not x%d)
def phi(q):return sum(gcd(v,q)==1 for v in range(1,q+1))
def smooth(d,q):
    while d>1:
        g=gcd(d,q)
        if g==1:return False
        d//=g
    return True
@lru_cache(maxsize=None)
def m(n,q=1):
    return sum((F(mu(j),j) for j in range(1,n+1) if gcd(j,q)==1),F(0))
def mq(u,q):
    return sum((F(mu(j),j) for j in range(q,u+1,q)),F(0))
assert [mu(n) for n in range(1,7)]==[1,-1,-1,0,-1,1]
for q in range(1,81):
    for n in range(1,97):
        assert m(n,q)==sum((m(n//d)/d for d in range(1,n+1) if smooth(d,q)),F(0))
print('PASS: example and cofactor identity (8), including repeated small primes')
for t in range(1,139):
    u=F(2*t+1,2)
    a=b=F(0)
    for q in range(1,t+1):
        assert mq(t,q)==F(mu(q),q)*m(t//q,q)
        if q%2:a+=u*u*phi(q)*(mq(t,q)**2+mq(t,2*q)**2)**2
        if mu(q):b+=F(phi(q),q*q)*(u/q)**2*m(t//q,q)**4
    assert 0<b<=a<=2*b
print('PASS: exact squarefree decomposition and both inequalities (9), 138 cutoffs')
FM=Fm=F(0);M=0;cum=F(0)
for j in range(1,401):
    M+=mu(j)
    cum+=m(j)
    assert M==(j+1)*m(j)-cum
    FM+=M**4*F(1,2)*(F(1,j**2)-F(1,(j+1)**2))
    Fm+=F(2*j+1,2)*m(j)**4
    assert FM<=81*Fm
print('PASS: first partial-summation identity (13) and exact integral comparisons, 400 steps')
for u in (1000,4096,F(16385,2)):
    V=1
    while (V+1)**5<=u:V+=1
    for d in range(1,V+1):
        D=next(k for k in range(1,d+1) if smooth(d,k))
        for j in range(1,1+V//d):
            lo=int(u/(d*(j+1)))
            hi=int(u/(d*j))
            n=hi//D-lo//D
            assert n==sum(1 for q in range(1,int(u/d)+1) if q%D==0 and u//(q*d)==j)
            assert F(u,d*j*(j+1))>=D
print('PASS: right-closed shifted steps of Section 5, integer and half-integer cutoffs')

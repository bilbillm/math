"""Finite consistency checks only; not a proof of an asymptotic estimate."""
from pathlib import Path
from hashlib import sha256
import math, functools

if not __debug__:
    raise RuntimeError("Run without -O; assertions are the checks.")
folder = Path(__file__).resolve().parent.parent / "papers"
assert sha256((folder / "49-50-pointwise-signs.pdf").read_bytes()).hexdigest() == "5c1b17f2335b702caf721164b0725a24ddfbed12d220c11147e005453b57e2f5"
assert sha256((folder / "49-50-pointwise-signs.tex").read_bytes()).hexdigest() == "19e64e1b20fb757c4ac4a8a419ecbea5e7cf0ed77264cce69ffd16aa9fa0df86"
print("PASS: 49-50-pointwise-signs PDF and TeX fingerprints")

from math import log, gcd
lam=1/log(2);delta=1-lam+lam*log(lam)
F=lambda c:c*(1+log(2/c))
assert abs(F(lam)-(2-delta))<1e-12
prev=2
for k in range(501):
 rho=k/1000
 c=min(2,2*(1-rho)/log(2))
 r=2-rho-F(c)/2
 assert r<=prev+1e-12 and c*c/2>1
 if rho<=1-log(2):assert abs(r-(1-rho))<1e-12
 if c<2:
  assert abs(.5*(1-rho)-.25*c*log(2))<1e-12
 prev=r
assert abs(2*prev-1-delta)<1e-12
print('PASS: 501 tilt/profile checks; delta = %.11f' % delta)
@functools.lru_cache(None)
def div(n):return [i for i in range(1,n+1) if n%i==0]
@functools.lru_cache(None)
def mu(n):return 1 if n==1 else -sum(mu(k) for k in div(n) if k<n)
M=lambda n,D:sum(mu(k) for k in div(n) if k<=D)
A=lambda n,D,t:sum(mu(k) for k in div(n) if k<=D and D<t*k)
for m in range(1,115):
 for p in (2,3,5,7):
  if m%p:
   for D in range(1,35):
    assert M(m*p,D)==M(m*p*p,D)==A(m,D,p)
print('PASS: pairing the least prime, including its square')
for m in range(1,75):
 if not mu(m):continue
 for r in (2,5,7):
  if m%r==0:continue
  for D in range(1,34):
   for t in (2,3,4):
    assert A(m*r,D,t)==A(m,D,t)-mu(m)*sum(mu(k) for k in div(m) if m*r<=k*D<t*m*r)
print('PASS: complement formula with the reversed endpoint conventions')
def ram(q,m):return sum(d*mu(q//d) for d in div(q) if m%d==0)
for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
 for m in range(1,100):
  j=1 if m%2==0 else 2
  a=1+mu(p)*ram(p,j)*ram(p,m)/(p-1)**2
  b=2 if p==2 else (1+1/(p-1) if m%p==0 else 1-1/(p-1)**2)
  assert abs(a-b)<1e-13
print('PASS: local factors for both residual parity classes')
for N in [2**(16*z) for z in range(4,15)]:
 D=1<<(N.bit_length()//16)
 assert D**16<=N<(D+1)**16
 assert 2*N<(D*2**(1/8))**16
print('PASS: sample dyadic endpoint margins')

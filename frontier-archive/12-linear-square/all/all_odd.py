"""Odd orders on the box: complete degree range. Exact, no SDP solver."""
from pathlib import Path
import importlib.util as iu
from hashlib import sha256
from math import comb,lcm,isqrt
import json
import numpy as np
from flint import fmpz_mat as ZZ
if not __debug__:raise SystemExit("Run without -O")
here=Path(__file__).resolve().parent
src=here/'base'/'check.py'
assert sha256(src.read_bytes()).hexdigest()=="44e805d71313c6d3d06bcb73bd07621092230facecc0d83b268690d06bd92006"
spec=iu.spec_from_file_location("odd_base",src)
base=iu.module_from_spec(spec)
spec.loader.exec_module(base)
r,h,z,w,T,V,R=base.r,base.h,base.z,base.w,base.T,base.V,base.R
red,sw,split,piv,rho,prime=base.red,base.sw,base.split,base.piv,base.rho,base.prime

# Direct finite problem with four linear generators.
def tk(k):
  a,b=1+0*z,z
  s,u=0*z,1+0*z
  for i in range(k):
     a,b=b,2*z*b-a
     s,u=u,2*z*u-s
  return a,s

def normal(k):
 P,S=tk(k)
 x,y=1-z,1-w
 s=R*k;m=red(s*(s+1));b=1+2*s
 Q=red((1-m*x)*P+x*S*(b-m*x))
 H=red(-(2-x)*S*(1-m*x)+P*(b-m*x))
 p0=P+r*(2-x)*S
 q0=P-r*x*S
 def div(a,d):
    g=a//d
    assert g*d==a
    return g
 U=red(p0+y*div(H-p0,x))
 J=red(q0+sw(P)-1+y*div(Q-q0-P+1,x))
 assert J.compose(r,h,z,z,T,V)==Q and U.compose(r,h,z,z,T,V)==H
 assert max(max(int(i+j) for (_,_,i,j,_,_),a in g.terms()) for g in (Q,H,U,J))==k
 vecs=lambda d:[tk(i)[0]*sw(tk(j)[0]) for i in range(d+1) for j in range(d+1-i)]
 A=[J]+[x*y*(x-y)*g for g in vecs(k-3)]
 B=[U]+[y*(x-y)*g for g in vecs(k-2)]
 goal=red(4*(1+s*s*(s*s-1)*x*y))
 bl=[('A',len(A)),('B',len(B))]
 co=[]
 for V0,wt in ((A,2-x),(B,x)):
    for i,a in enumerate(V0):
       for j,c in enumerate(V0[:i+1]):
          f=red(wt*a*c);co.append((f+sw(f))*(1+(i!=j)))
 co.append(goal)
 keys=sorted({(int(i),int(j)) for g in co for (a,b0,i,j,t_,v),m_ in g.terms() if i<=j})
 ix={k0:j for j,k0 in enumerate(keys)}
 M=np.zeros((len(keys)+2,len(co),2),dtype=object)
 for l,g in enumerate(co):
    for (a,b0,i,j,t_,v),m_ in g.terms():
       if i<=j:M[ix[(int(i),int(j))],l,a]=int(m_)
 M[-2,0,0]=M[-2,-1,0]=M[-1,split(len(A)),0]=M[-1,-1,0]=1
 return bl,M

# Each matrix is a+b sqrt(2), integral a,b after common denominator.
# Approximate a positive multiple to < 2 in each entry, then subtract 2n I.
def dettest(a,b,bl):
    assert a.dtype==b.dtype==object
    start=0;count=0
    for name,n in bl:
        stop=start+split(n)
        x=[int(i) for i in a[start:stop]]
        y=[int(i) for i in b[start:stop]]
        t=max(abs(i).bit_length() for i in x+y)+1
        p=2*t+136
        root=isqrt(2<<(2*p))
        c=[(i<<p)+j*root for i,j in zip(x,y)]
        ell=max(t,max(abs(i).bit_length() for i in c)-120)
        M=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1):M[i][j]=M[j][i]=c[split(i)+j]//(1<<ell)
            M[i][i]-=2*n
            assert ZZ([row[:i+1] for row in M[:i+1]]).det()>0,(name,i)
            count+=1
        start=stop
    assert start==len(a)-1
    return count

def correct(Z,bl,p,q):
    q=np.array(q,dtype=object);U=Z
    assert len(p)<=len(Z) and Z.dtype==object
    assert len(q)==Z.shape[1] and len(set(p))==len(p) and max(p)<len(q) and min(p)>=0
    if len(p)<len(U):
        AA=U[:,:,0];BB=U[:,:,1]
        C=np.asarray((AA%1000000007+BB%1000000007*rho)%1000000007,dtype=np.int64)
        rows=piv(C.T);assert len(rows)==len(p)
        U=U[rows]
    A0=U[:,p,0];B0=U[:,p,1]
    L=prime
    M=np.asarray((A0%L+(B0%L)*rho)%L,dtype=np.int64)
    assert len(piv(M))==len(p)
    R=ZZ(np.block([[A0,2*B0],[B0,A0]]).tolist())
    rhs=ZZ([[a] for a in np.vstack([U[:,:,0],U[:,:,1]])@q])
    v=[x[0] for x in R.solve(rhs).tolist()]
    d=lcm(*(int(x.denominator) for x in v))
    v=[int(x*d) for x in v];a=q*d;b=np.zeros(len(a),dtype=object)
    a[p]-=v[:len(p)];b[p]-=v[len(p):]
    # A negative right coefficient is the normalization.
    u,v=-a[-1],-b[-1]
    assert (u>=0 and v>=0 and u+v>0) or (u>0 and v<0 and u*u>2*v*v) or (u<0 and v>0 and u*u<2*v*v)
    assert not (Z[:,:,0]@a+2*Z[:,:,1]@b).any() and not (Z[:,:,1]@a+Z[:,:,0]@b).any()
    count=dettest(a,b,bl);return count,a,b

# Interval proof for the quadratic module.
def coefficients(F,ex,u,bit=96):
    # M(s) = diag(2^ex) F((s+1)/16) diag(u).
    # M = sum_l T_l(s) M_l ; exact shadow with sqrt(2) floored at bit 208.
    assert F.dtype==object or F.dtype==np.int64
    assert F.shape==(124,867,2,93) and int(abs(F).max())<2**74
    assert max(ex)<=0 and min(ex)>=-48 and min(u)>=1 and max(u)<=576
    h=208;q=isqrt(2<<(2*h))
    assert q*q<2<<(2*h)<(q+1)**2
    m=F.shape[-1]-1; den=1<<(5*m+h-bit)
    D=np.zeros((m+1,F.shape[0],F.shape[1]),dtype=object)
    for j in range(m+1):
        i,k=np.nonzero((F[:,:,0,j]!=0)|(F[:,:,1,j]!=0))
        if not len(i):continue
        Z=(F[i,k,0,j].astype(object)*(1<<h)+F[i,k,1,j].astype(object)*q)*u[k].astype(object)
        Z=Z*(1<<(5*(m-j)))
        for l in range(j+1):
            D[l,i,k]+=Z*(comb(2*j,j+l)*(1 if not l else 2))
    denrow=np.array([den<<int(-j) for j in ex],dtype=object)
    D=(D+(denrow//2)[:,None])//denrow[:,None]
    while not D[-1].any(): D=D[:-1]
    return D
def polyprod(U,V):
    # Chebyshev, return twice product
    Z=[ZZ(U[0].nrows(),V[0].ncols()) for i in range(len(U)+len(V)-1)]
    for i,x in enumerate(U):
        for j,y in enumerate(V):
            H=x*y
            Z[i+j]+=H
            Z[abs(i-j)]+=H
    return Z
def up(A):
    return sum(isqrt(int(sum(v*v for v in m.entries())))+1 for m in A)
def certify(F,bl,data):
    e,W,B,X=map(data.__getitem__,('ex','W','B','X'))
    assert W.shape==(867,124) and B.shape==(32,124,124) and X.shape==(23,867)
    u=factors(bl)
    W=ZZ(W.tolist());B=[ZZ(m.tolist()) for m in B]
    v=[ZZ(m[:,None].tolist()) for m in X]
    print('bounds',up([W]),up(B),up(v),flush=True)
    assert up([W])<(12<<24) and up(B)<(1<<59) and up(v)<(32<<54)
    M=[ZZ(m.tolist()) for m in coefficients(F,e,u)]
    print('M degree',len(M)-1,flush=True)
    P=[m*W for m in M]
    R=polyprod(B,P);den=1<<(96+24+30+1)
    for i in range(124):R[0][i,i]-=den
    n0=up(R)
    print('R',n0,den,flush=True)
    assert n0*4<den
    S=polyprod(B,polyprod(M,v));den=1<<(96+54+30+2)
    n1=up(S)
    print('S',n1,den,flush=True)
    assert n1*(1<<18)<den
    return X
def controls(X,a,L):
    n=len(X)-1
    C=np.zeros((n+1,n+1),dtype=object)
    C[0,0]=1;C[1,0]=a;C[1,1]=2
    for j in range(2,n+1):
        C[j]=2*a*C[j-1]+4*np.roll(C[j-1],1)-L**2*C[j-2]
    for j in range(n+1):C[j]*=L**(n-j)
    d=lcm(*(comb(n,j) for j in range(n+1)))
    B=np.array([[comb(i,m)*(d//comb(n,m)) for m in range(n+1)] for i in range(n+1)],dtype=object)
    return (B@C.T)@X.astype(object),d*L**n*2**54
def checkX(X,bl,te=0):
    L=1<<te;cnt=0
    for i in range(L):
        H,d=controls(X,2*i-L,L);sl=0
        for vec in H:
            pos=0
            if not -vec[-1]>d//4096:return False,(i,'rhs')
            for name,n in bl:
                u,v=np.tril_indices(n)
                A=np.zeros((n,n),dtype=object)
                A[u,v]=A[v,u]=vec[pos:pos+len(u)]
                for p in range(n):A[p,p]-=d//4096
                pos+=len(u)
                for p in range(1,n+1):
                    if ZZ(A[:p,:p].tolist()).det()<=0:return False,(i,name,p)
                    cnt+=1
            assert pos==866
        print('controls through',i,'/',L,'minors',cnt,flush=True)
    return True,cnt
def factors(bl):
    out=[]
    def scale(name,i):
        if i==0 and name in ('A','B'):return 1
        if name=='B':return 1 if i in (2,4,5,6,7,11,12,13,16,18,19,22,24,25) else 3
        if name=='C':return 1 if i in (0,3,4,5,7,8,9,12,14,16,17,18,19) else 3
        if name=='A':return 4
        if name=='W00':return (1,12,24)[i]
        if name=='U00':return (1,6,6)[i]
        if name=='P11':return 16
        return 1
    return np.array([scale(name,i)*scale(name,j) for name,n in bl for i in range(n) for j in range(i+1)]+[1],dtype=np.int64)

def one(k,F,bl,seeds):
    data=seeds[str(k)]
    assert all(type(i)==int for i in data['p']+data['q'])
    if k<=10:
        bl,Z=normal(k)
    else:
        Z=base.evalk(F,k)
        assert len(data['p'])==len(Z)==124
    n,a,b=correct(Z,bl,data['p'],data['q'])
    assert n==sum(d for _,d in bl)
    print("PASS k =",k,"family",("linear" if k<=10 else "quadratic"),"positive minors",n,flush=True)
def main():
    seeds=json.loads((here/'small.json').read_text())
    assert set(seeds)=={str(k) for k in range(1,64)}
    for k in range(1,11):one(k,None,None,seeds)
    A,bl,keys=base.entry()
    assert A.shape==(657,867,2,43)
    assert len(base.compress(A))==124
    F=base.flat(base.choose(A))
    del A
    for k in range(11,64):one(k,F,bl,seeds)
    for ch in [base.ch5,base.ch6,base.ch7,base.ch8]:
        F=base.step(F,bl,ch(bl),f=2 if ch==base.ch5 else 1)
        print("transformed",F.shape,flush=True)
    with np.load(here/'curve.npz',allow_pickle=False) as D:
        data={k:D[k] for k in ('ex','W','B','X')}
        assert all(x.dtype==np.int64 for x in data.values())
        assert data['ex'].shape==(124,)
    X=certify(F,bl,data)
    assert checkX(X,bl,0)==(True,2208)
    print("PASS interval k >= 64; all odd N >= 3; linear orders 2 through 11")
if __name__=='__main__':main()

"""Integer verifier for the all-even supplement. Based on the frozen eventual certificate."""
import hashlib, importlib.util, sys, time, json
from pathlib import Path
from math import lcm,comb,isqrt
from flint import fmpz_mat as ZZ
import numpy as np
if not __debug__: raise SystemExit("Do not disable assertions.")
root=Path(__file__).resolve().parent
script=root/'base'/'check.py'
assert hashlib.sha256(script.read_bytes()).hexdigest()=="e5e11841422b866e5d59c83d139e01fb19492c3969ba51f8747ed10c8b4937de"
spec=importlib.util.spec_from_file_location('base',script)
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
p,r=base.prime,base.rho
basis,congruence,changes,sc1,sc2=base.basis,base.congruence,base.changes,base.sc1,base.sc2
simplify,null,multiply=base.simplify,base.null,base.multiply
def piv(A):return base.piv(A,p)
def choose(A):
    M=(A[:,:,0,:]%p+(A[:,:,1,:]%p)*r)%p
    G=M[:,:,-1]
    for i in range(M.shape[-1]-2,-1,-1):G=(1234*G+M[:,:,i])%p
    R=piv(G.T)
    assert len(R)==94
    return A[R]
def flat(A):
    B=simplify(A.copy())
    for d in range(100):
        R,S,den,U,V=null(B[:,:,:,0])
        print('step',d,'rows',len(B),'rank',len(R),'height',int(abs(B).max()).bit_length(),flush=True)
        if not len(S):return B
        width=B.shape[1]*B.shape[-1];f=B[R].transpose(0,2,1,3).reshape(len(R),2*width)
        M=np.column_stack([U,V]); col=np.vstack([f,np.column_stack([2*f[:,width:],f[:,:width]])])
        h=multiply(M,col).reshape(len(S),2,B.shape[1],B.shape[-1]).transpose(0,2,1,3)
        D=B[S]*den[:,None,None,None]-h
        assert not D[:,:,:,0].any()
        R1=simplify(D); Q=np.concatenate((B[R],R1),axis=0);assert len(Q)==len(A)
        if int(abs(Q).max())<2**58:Q=Q.astype(np.int64)
        B=Q
    raise AssertionError('excess iterations')
def dettest(a,b,bl):
    cols,sl,diag,fac=basis(bl)
    nmin=0
    for name,n in bl:
        G=sl[name];u,v=np.tril_indices(n)
        X=np.zeros((n,n),dtype=object);Y=X.copy()
        X[u,v]=a[G];Y[u,v]=b[G]
        C,E=1,0
        for i in range(n):
            u=int(X[i,i]);v=int(Y[i,i])
            sign=(u>=0 and v>=0 and u+v>0) or (u>0 and v<0 and u*u>2*v*v) or (u<0 and v>0 and u*u<2*v*v)
            assert sign,(name,i,u.bit_length(),v.bit_length())
            nmin+=1
            for j in range(i+1,n):
                for k in range(i+1,j+1):
                    a0,b0=X[j,k],Y[j,k];c,d=X[j,i],Y[j,i];e,f=X[k,i],Y[k,i]
                    x,y=u*a0+2*v*b0-c*e-2*d*f,u*b0+v*a0-c*f-d*e
                    den=C*C-2*E*E
                    xx,rr=divmod(C*x-2*E*y,den);yy,ss=divmod(C*y-E*x,den)
                    assert rr==ss==0
                    X[j,k]=xx;Y[j,k]=yy
            C=u;E=v
    return nmin
def evalk(U,k):
    return U@np.array([k**j for j in reversed(range(U.shape[-1]))],dtype=object)
def correct(Z,bl,p,q):
    q=np.array(q,dtype=object);U=Z
    assert len(q)==491 and len(set(p))==len(p) and max(p)<491 and min(p)>=0
    if len(p)<len(U):
        AA=U[:,:,0];BB=U[:,:,1]
        C=np.asarray((AA%1000000007+BB%1000000007*r)%1000000007,dtype=np.int64)
        rows=piv(C.T);assert len(rows)==len(p)
        U=U[rows]
    A0=U[:,p,0];B0=U[:,p,1]
    L=base.prime
    M=np.asarray((A0%L+(B0%L)*base.rho)%L,dtype=np.int64)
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
def fullscaled(Z,bl,k):
    cols=basis(bl)[0];U=np.array(Z,dtype=object)
    for mode in (1,2):
        sc=sc1 if mode==1 else sc2
        S=np.array([k**(2-sc.get((name,i),0)-sc.get((name,j),0)) for name,i,j in cols]+[k*k],dtype=object)
        if mode==2: U=congruence(U[...,None],bl,changes)[...,0]
        U*=S[None,:,None]
    return U

def physical4(U,keys):
    T=[1,0,-8,0,8];S=[0,-4,0,8]
    L=[]
    for j in range(3):
        a=T if j>=1 else S;b=T if j>=2 else S
        L.append(np.array(np.convolve(a,b),dtype=object))
    n=31
    H=np.zeros((len(keys),n,n),dtype=np.int64)
    for i,(z,w,t,v) in enumerate(keys):
        f=np.zeros(n,dtype=np.int64);g=f.copy()
        f[z:z+len(L[t])]=L[t];g[w:w+len(L[v])]=L[v]
        H[i]=np.outer(f,g)
        if (z,t)!=(w,v):H[i]+=H[i].T
    mask=np.any(H!=0,axis=0)&np.triu(np.ones((n,n),dtype=bool))
    X=H[:,mask].T
    Z=ZZ(X.tolist())*ZZ(U[:-2].reshape(len(keys),-1).tolist())
    M=np.concatenate((np.array(Z.tolist(),dtype=object).reshape(-1,U.shape[1],2),U[-2:]),axis=0)
    return M
def coefficients(F,ex,u,bit=72):
    # M(s) = diag(2^ex) F((s+1)/16) diag(u).
    # M = sum_l T_l(s) M_l ; exact shadow with sqrt(2) floored at bit 208.
    assert F.shape==(94,491,2,65) and int(abs(F).max())<2**59
    assert max(ex)<=0 and min(ex)>=-48 and min(u)>=1 and max(u)<=900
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
    assert W.shape==(491,94) and B.shape==(13,94,94) and X.shape==(24,491)
    u=np.array([ (1 if i==0 and name in ('A','B') else 30)*(1 if j==0 and name in ('A','B') else 30) for name,n in bl for i in range(n) for j in range(i+1)]+[1])
    W=ZZ(W.tolist());B=[ZZ(m.tolist()) for m in B]
    v=[ZZ(m[:,None].tolist()) for m in X]
    print('scaled norm bounds',up([W]),up(B),up(v),flush=True)
    assert up([W])<10<<12 and up(B)<1<<58 and up(v)<64<<42
    M=[ZZ(m.tolist()) for m in coefficients(F,e,u)]
    print('M degree',len(M)-1,flush=True)
    P=[m*W for m in M]

    R=polyprod(B,P);den=1<<(72+12+36+1)
    for i in range(94):R[0][i,i]-=den
    n0=up(R)
    print('R',n0,den,flush=True)
    assert n0*4<den
    S=polyprod(B,polyprod(M,v));den=1<<(72+42+36+2)
    n1=up(S)
    print('S',n1,den,flush=True)
    assert n1*(1<<20)<den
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
    return (B@C.T)@X.astype(object),d*L**n*2**42
def checkX(X,bl,te=4):
    L=1<<te;cnt=0
    for i in range(L):
        H,d=controls(X,2*i-L,L);sl=0
        for vec in H:
            pos=0
            if not -vec[-1]>d//2048:return False,(i,'rhs')
            for name,n in bl:
                u,v=np.tril_indices(n)
                A=np.zeros((n,n),dtype=object)
                A[u,v]=A[v,u]=vec[pos:pos+len(u)]
                for p in range(n):A[p,p]-=d//2048
                pos+=len(u)
                for p in range(1,n+1):
                    if ZZ(A[:p,:p].tolist()).det()<=0:return False,(i,name,p)
                    cnt+=1
            assert pos==490
        print('controls through',i,'/',L,'minors',cnt,flush=True)
    return True,cnt

def keys4():
    _,co,goal=base.system(1)
    return np.array(sorted({(int(x),int(y),int(t),int(v)) for G in co+[goal] for (a,b,x,y,t,v),q in G.terms() if (x,t)<=(y,v)}), dtype=int)
def main():
    A,bl=base.entry()
    # Generic bound for ALL nonzero specializations.
    assert len(base.compress(A))==94
    # A separate, smaller-height set of equations used below.
    F=flat(choose(A))
    G=congruence(flat(base.shift(F,bl,sc1)),bl,changes)
    F1=flat(base.shift(G,bl,sc2))
    F2=flat(base.shift(G,bl,sc2,2))
    print('scaled shapes',F1.shape,F2.shape,flush=True)
    with np.load(root/'curve.npz',allow_pickle=False) as data:
        assert all(data[k].dtype==np.int64 for k in ('W','B','X','ex'))
        X=certify(F2,bl,data)
        assert checkX(X,bl,2)==(True,8736)
    print('PASS all k >= 64',flush=True)
    D=json.loads((root/'small.json').read_text(encoding='utf-8'))
    for k in range(4,64):
        if k==4:
            Z=physical4(fullscaled(evalk(A,k),bl,k),keys4())
        else:
            Z=evalk(F1,k)
        x=D[str(k)]
        assert len(x['p'])==(11 if k==4 else 94)
        count,a,b=correct(Z,bl,x['p'],x['q'])
        assert count==91
        print('PASS finite k =',k,'rows',len(x['p']),'positive minors',count,flush=True)
    print('PASS all even N >= 8')
if __name__=='__main__':main()

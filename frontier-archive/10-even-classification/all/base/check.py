# Exact coefficient matrix Q(sqrt(2))[h]; z,w spatial, T,V dehomogenized.
from flint import fmpz_mpoly_ctx
from types import SimpleNamespace as NS
import json,sys
import numpy as np
CTX=fmpz_mpoly_ctx.get(('r','h','z','w','T','V'))
r,h,z,w,T,V=CTX.gens();root=r*r-2
def red(p):return p%root
def sw(p):return p.compose(r,h,w,z,V,T)
def split(i):return i*(i+1)//2
R=1+r
D=1-z*z;W=1-w*w;t=z-w
unit=T*T+D
def index():
    out=NS(E=[],O=[],U=[],W=[])
    Us=[];Ws=[];Ms=[];Ns=[];p23=[];p2s=[]
    for l in range(2):
        q=1-l*h;U,S=(T,D**0) if l==0 else (z*T+D,z-T)
        U1,S1=z*U+D*S,z*S-U
        a,b,c,d=[q*q-j*j*h*h for j in (1,2,3,4)]
        R1=z*h*S-q*U;R2=3*h*z*R1-a*D*S;R3=5*h*z*R2-b*D*R1
        R4=7*h*z*R3-c*D*R2
        out.E.extend([(l,(q*U1-h*S)*D**2),(l,h*R2*D),(l,h*R4)])
        out.O.extend([(l,S1*D**2),(l,h*R1*D),(l,h*R3)])
        M=q*q*a*b*D**4*unit-2*h*h*(S*S*a*b*D**4+5*R2**2*D**2)
        N=q*q*a*b*c*D**4*unit-2*h*h*(3*R1**2*b*c*D**3+7*R3**2*D)
        J3=q*q*a*b*D**4*unit-h*h*(S*S*a*b*D**4+5*R2**2*D**2+3*R1**2*b*D**3)
        J4=J3*c-7*h*h*R3**2*D
        J5=J4*d-9*h*h*R4**2
        M=M*c*d-18*h*h*R4**2
        Us.append(J4);Ws.append(J5);Ms.append(M);Ns.append(N);p2s.append(q*q*a*b*c*d);p23.append(q*q*a*b*c)
    aux=h*(2*z*T+D-T*T)*D**4
    out.U=[Ms[0]*p2s[1]+(1-h)*Ms[1]*p2s[0]+aux*p2s[0]*p2s[1],Us[0]]
    out.W=[Ns[0]*p23[1]+(1-h)*Ns[1]*p23[0]-aux*p23[0]*p23[1],Ws[0]]
    return out

def lead():
    dc=red((R**2-R*h)*(T-z)-R**2)
    dz=red(dc*D-R**2*(T-h)*(1+z))
    ec=red(-2*(R**2-R*h)*(T-z)+(2+r)*h)
    ez=red(ec*D+(2+r)*h*(T-h)*(1+z))
    dm=-dz.compose(r,h,-z,w,-T,V)
    em=-ez.compose(r,h,-z,w,-T,V)
    jp=1-2*h+3*(r-1)*h*h;jm=1-2*h
    sc=red(4*(1-h)*jp*jm)
    T1=z*T+D;S1=z-T
    a0=T*V-(1-z*w)
    b0=r*(V+T-t)
    lz=h*(1-h+S1);lm=h*(-1+h+S1)
    leadA=red(h*h*(sc*a0*D*W+3*(r-1)**2*t*t*((dz+dm)*sw(dz+dm)*jm+(dz-dm)*sw(dz-dm)*jp)))*D*W
    leadB=red((2*h*h*(1-h)*b0*D-t*(ez*sw(lz)+em*sw(lm)))*jp*jm)*D*W**2
    s=R-h
    goal=red(sc**2*(h**4+s*s*(s*s-h*h)*t**2))*unit*sw(unit)*D**4*W**4
    return leadA,leadB,goal

def system(prune=1):
    L=index();a,b,goal=lead()
    def wedge(Z,p):
        return [t*(x*sw(y)-y*sw(x)) for i,(ix,x) in enumerate(Z) for jy,y in Z[:i] if ix^jy==p]
    def rect(p):
        return [t*x*sw(y) for ix,x in L.O for jy,y in L.E if ix^jy==p]
    def without(v,ix):return [e for i,e in enumerate(v) if i not in ix]
    blocks=[];coeff=[]
    def add(name,v,wt=1,pair=False):
        if not v:return
        blocks.append((name,len(v)))
        for i,x in enumerate(v):
            for j,y in enumerate(v[:i+1]):
                p=(x*y)*wt
                if pair:p+=sw(p)
                if i!=j:p=p*2
                coeff.append(red(p))
    v=[b]+rect(1);v[1]-=(1-h)*v[10];v.pop(10)
    add('A',[a]+wedge(L.E,1)[:-1])
    add('B',v,D,True)
    add('Ao',wedge(L.E,0))
    add('Bo',without(rect(0),[0,9] if prune else [9]),D,True)
    add('V0',wedge(L.O,0),D*W)
    add('V1',wedge(L.O,1),D*W)
    for i,U in enumerate(L.U):
        for p in range(2):
            add('U%d%d'%(i,p),[t*sw(e) for ei,e in L.O if ei==p],W*U,True)
            add('W%d%d'%(i,p),[t*sw(e) for ei,e in L.E if ei==p],L.W[i],True)
        for j,Q in enumerate(L.W):
            if i==j==0:continue
            add('C%d%d'%(i,j),[t],U*sw(Q),True)
    return blocks,coeff,goal

def entry():
    blocks,co,goal=system(1)
    terms=[]
    for j,g in enumerate(co+[goal]):
        assert sw(g)==g
        for (r,i,z,w,t,v),a in g.terms():
            if (z,t)>(w,v):continue
            terms.append(((z,w,t,v),j,r,i,a))
    keys=sorted({k for k,j,r,i,a in terms})
    d=max(int(i) for k,j,r,i,a in terms)
    A=np.zeros((len(keys)+2,len(co)+1,2,d+1),dtype=np.int64)
    ix={k:l for l,k in enumerate(keys)}
    for k,j,r,i,a in terms:A[ix[k],j,r,i]=int(a)
    A[-2,0,0,0]=A[-2,-1,0,0]=1
    A[-1,split(blocks[0][1]),0,0]=A[-1,-1,0,0]=1
    print('A',A.shape,'height',np.max(abs(A)))
    assert A.shape==(582,491,2,30) and int(abs(A).max()) < 2**55
    return A,blocks
from flint import fmpz_mat as ZZ, nmod_mat
from math import gcd,lcm
from pathlib import Path
import math
prime=1000000007
rho=pow(2,(prime+1)//4,prime)
assert rho*rho%prime==2
def piv(A,p):
    m,n=A.shape
    R,rk=nmod_mat(m,n,A.flatten().tolist(),p).rref()
    R=np.array(R.tolist(),dtype=np.int64)[:rk]
    return np.argmax(R!=0,axis=1)
def simplify(A):
    B=[]
    for q in A:
        nz=np.where(np.any(q!=0,axis=(0,1)))[0]
        if not len(nz): continue
        if nz[0]>0:q=np.roll(q,-nz[0],axis=-1)
        c=0
        for a in q.flat:
            if a: c=math.gcd(c,int(a))
            if c==1:break
        if c>1:q=q//c
        B.append(q)
    return np.array(B,dtype=A.dtype)
def null(A0,p=prime,r=rho):
    E=np.asarray((A0[:,:,0]%p+(A0[:,:,1]%p)*r)%p,dtype=np.int64)
    R=piv(E.T,p); C=piv(E,p);S=np.setdiff1d(np.arange(len(A0)),R)
    if len(S)==0:return R,S,None,None,None
    B=A0[R][:,C,:];D=A0[S][:,C,:]
    lhs=np.block([[B[:,:,0],B[:,:,1]],[2*B[:,:,1],B[:,:,0]]]).T.tolist()
    rhs=np.column_stack([D[:,:,0],D[:,:,1]]).T.tolist()
    P=ZZ(lhs).solve(ZZ(rhs)).transpose().tolist()
    L=[];den=[]
    for row in P:
        d=math.lcm(*(int(x.denominator) for x in row))
        L.append([int(d*x) for x in row]);den.append(d)
    F=np.array(L,dtype=object)
    return R,S,np.array(den,dtype=object),F[:,:len(R)],F[:,len(R):]
def multiply(A,B):
    if int(abs(A).max())*int(abs(B).max())*A.shape[1] < (1<<60):
        return np.asarray(A,dtype=np.int64)@np.asarray(B,dtype=np.int64)
    return np.array((ZZ(A.tolist())*ZZ(B.tolist())).tolist(),dtype=object)
def compress(A):
    B=simplify(A.copy())
    for d in range(120):
        if not len(B):return B
        ww=np.any(B!=0,axis=(1,2))
        degree=B.shape[-1]-1-np.argmax(ww[:,::-1],axis=-1)
        height=abs(B).max(axis=(1,2,3))
        ix=np.lexsort((height,degree));B=B[ix]
        R,S,den,U,V=null(B[:,:,:,0])
        print(d,'rows',len(B),'rank',len(R),'height',int(max(height)).bit_length(),'max degree',max(degree),flush=True)
        if not len(S):return B

        K=np.flatnonzero(np.any(U!=0,axis=0)|np.any(V!=0,axis=0))
        M=np.column_stack([U[:,K],V[:,K]])
        iz=np.any(B[R[K]]!=0,axis=(0,2))
        c0,c1=np.nonzero(iz)
        f=B[R[K]][:,c0,:,c1].transpose(1,2,0)
        col=np.vstack([f.reshape(len(K),-1), np.stack([2*f[:,1],f[:,0]],axis=1).reshape(len(K),-1)])
        assert M.dtype==object
        U=multiply(M,col).reshape(len(S),2,-1)
        D=B[S]*den[:,None,None,None]
        D[:,c0,:,c1]-=U.transpose(2,0,1)
        assert not D[:,:,:,0].any()
        R1=simplify(D)
        Q=B[R] if not len(R1) else np.concatenate((B[R],R1),axis=0)
        if int(abs(Q).max())<2**58:Q=Q.astype(np.int64)
        B=Q
    raise ArithmeticError("too many pivots")
def basis(bl):
    from types import SimpleNamespace as NN
    cols=[];sl={}
    for name,n in bl:
        start=len(cols)
        cols.extend((name,i,j) for i in range(n) for j in range(i+1))
        sl[name]=slice(start,len(cols))
    return cols,sl,None,None
def congruence(F,bl,changes):
    cols,sl,diag,factor=basis(bl)
    G=F.astype(object)
    for name,terms in changes.items():
        n=dict(bl)[name];begin=sl[name].start
        def idx(i,j):
            if i<j:i,j=j,i
            return begin+i*(i+1)//2+j
        v=[{i:(1,0)} for i in range(n)]
        for pivot,X in terms:
            assert X[pivot]==1
            for p,_ in terms:
                if p!=pivot:assert X[p]==0
            for i,x in enumerate(X):
                if x==0 or i==pivot: continue
                if type(x)==int:x=(x,0)
                v[i][pivot]=(-x[0],-x[1])
        for i in range(n):
            for j in range(i+1):
                rows={}
                for a,(x,y) in v[i].items():
                    for b,(u,w) in v[j].items():
                        cd=(1 if i==j else 2)*(2 if a==b else 1)
                        f,g=rows.get(idx(a,b),(0,0));rows[idx(a,b)]=(f+cd*(x*u+2*y*w),g+cd*(x*w+y*u))
                P=G[:,idx(i,j)];P[:]=0
                for k,(f,g) in rows.items():
                    assert f%2==g%2==0
                    f//=2;g//=2
                    v0=F[:,k].astype(object)
                    if f:P+=v0*f
                    if g:
                        P[:,0]+=2*g*v0[:,1];P[:,1]+=g*v0[:,0]
    return G
X=[0,1,0,0,1,0,0,-1,0,0,1,-1,0,0,0,0,0,0]
Y=[(-12,-8),0,-1,1,1,0,0,-1,0,0,-1,1,1,0,0,-1,0,0]
Z=[1,-1,-1,0,0,1,0,0]
changes={'B':[(1,X),(12,Y)],'Bo':[(0,Z+[0]*8),(8,[0]*8+Z)]}
sc2={(b,j):1 for b,pairs in changes.items() for j,X in pairs}
sc1={('A',1):1, ('B',1):1, ('V1',0):1}
for k in ('U00','U01','U10','U11','W00','W01','W10','W11'):sc1[k,0]=1
def shift(F,bl,sc,step=1):
    cols,_,_,_=basis(bl)
    powers=[sc.get((name,i),0)+sc.get((name,j),0) for name,i,j in cols]+[0]
    m=step*(F.shape[-1]-1)+1
    A=np.zeros(F.shape[:-1]+(m+max(powers),),dtype=F.dtype)
    for j,i in enumerate(powers):
        A[:,j,:,i:i+m:step]=F[:,j]
    return A
def solve0(G,bl):
    U=G[:,:,:,0].astype(object)
    data=json.loads(Path(__file__).with_name("center.json").read_text())
    p=np.array(data['pivot']);q=np.array(data['center'],dtype=object)
    assert U.shape==(94,491,2) and len(q)==491 and len(p)==94 and len(set(p))==94
    A0=U[:,p,0];B0=U[:,p,1]
    R=ZZ(np.block([[A0,2*B0],[B0,A0]]).tolist())
    rhs=ZZ([[a] for a in np.vstack([U[:,:,0],U[:,:,1]])@q])
    v=[x[0] for x in R.solve(rhs).tolist()]
    d=lcm(*(int(x.denominator) for x in v))
    v=[int(x*d) for x in v];a=q*d;b=np.zeros(len(a),dtype=object)
    a[p]-=v[:len(p)];b[p]-=v[len(p):]
    assert int(a[-1])<0 and int(a[-1])**2>2*int(b[-1])**2
    assert not (U[:,:,0]@a+2*U[:,:,1]@b).any() and not (U[:,:,1]@a+U[:,:,0]@b).any()
    from flint import fmpz as Z
    def solve(U,W):
        A=U.astype(object);B=W.astype(object)
        out=[]
        n=len(A)
        C=Z(1);E=Z(0)
        for l in range(n):
            u=int(A[l,l]);v=int(B[l,l])
            sign=(u>=0 and v>=0 and u+v>0) or (u>0 and v<0 and u*u>2*v*v) or (u<0 and v>0 and u*u<2*v*v)
            if not sign:raise ValueError((l,u,v))
            out.append(max(abs(u),abs(v)).bit_length())
            for j in range(l+1,n):
                for k in range(l+1,j+1):
                    a0,b0=A[j,k],B[j,k]
                    c,d=A[j,l],B[j,l];e,f=A[k,l],B[k,l]
                    x,y=u*a0+2*v*b0-c*e-2*d*f,u*b0+v*a0-c*f-d*e
                    den=C*C-2*E*E
                    xx,rr=divmod(C*x-2*E*y,den)
                    yy,ss=divmod(C*y-E*x,den)
                    assert rr==ss==0
                    A[j,k]=int(xx);B[j,k]=int(yy)
            C=Z(u);E=Z(v)
        return out
    cols,sl,diag,factor=basis(bl)
    for name,n in bl:
        X=np.zeros((n,n),dtype=object);Y=X.copy();i,j=np.tril_indices(n);X[i,j]=a[sl[name]];Y[i,j]=b[sl[name]]
        print(name,n,'positive principal determinants largest bits',max(solve(X,Y)))
    print('PASS',sum(n for _,n in bl),'leading principal minors')
def main():
    assert __debug__, "run without -O"
    A,b=entry()
    g=compress(A)
    assert len(g)==94
    F=compress(shift(g,b,sc1))
    H=compress(shift(congruence(F,b,changes),b,sc2,2))
    solve0(H,b)
if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    main()

"""Exact checker for the odd-order box supplement. No solver required."""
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

def rev(g):return g.compose(r,h,-z,-w,-T,-V)
def mir(g):return g.compose(r,h,-z,w,-T,V)
def leadodd():
    q=(1-h)*(2-h)
    c=red(R*(R+h))
    F=-(1+z)*(T-h)-D
    G=red(-(2+r)*h*F+((R*h*h+R**2)-c*(T-z))*D)
    gm=mir(G);d=red((2+r)*h*(1-h)+R*h*h+R**2-c*(1-h))
    a=T*V-(1-z*w)-r*((1-z)*V+(1-w)*T)
    b=T*V-(1-z*w)+r*(z*V+w*T)
    A=red(h*h*(q*a*D*W+3*c*t*t*F*sw(F)))*D*W
    B=red(q*(h*h*b*D*W-h*t*(G*W+sw(gm)*D-d*D*W)))*D*W
    goal=red(4*q*q*(h**4+R*R*(R*R-h*h)*t*t))*unit*sw(unit)*D**4*W**4
    assert A==sw(A)
    assert B==rev(sw(B))
    return A,B,goal
def systemodd():
    L=index();a,b,goal=leadodd()
    X=[x for _,x in L.E]+[(1-z)*x for _,x in L.O]
    Z=X[:7]
    for j in (4,5):
        Z[j]=(X[j]-X[j-3])//h
        assert h*Z[j]==X[j]-X[j-3]
    wedge=[t*(x*sw(y)-y*sw(x)) for i,x in enumerate(Z) for y in Z[:i]]
    sym=[t*(mir(x)*sw(y)+mir(y)*sw(x)) for i,x in enumerate(Z) for j,y in enumerate(Z[:i+1])]
    anti=[t*(mir(x)*sw(y)-mir(y)*sw(x)) for i,x in enumerate(Z) for y in Z[:i]]
    coeff=[];blocks=[]
    def add(name,Y,wt=1,pair=0):
        blocks.append((name,len(Y)))
        print(name,len(Y),flush=True)
        for i,x in enumerate(Y):
            for j,y in enumerate(Y[:i+1]):
                g=x*y*wt
                if pair==1:g=g+rev(g)
                if pair==2:g=g+sw(g)
                coeff.append(red(g)*(1 if i==j else 2))
    add('A',[a]+wedge,(1+z)*(1+w),1)
    Y=[x for i,x in enumerate([b]+sym) if i not in (6,10)]
    for j,v in {12:-2*(1-h*h),17:2*(1-h*h)*(1+2*h)*(1+3*h),20:1,23:2-2*h,26:1}.items():
        Y[j]-=v*Y[1]
    Y.pop(1)
    add('B',Y,(1-z)*(1+w),2)
    anti[18]+=anti[3];anti.pop(3)
    add('C',anti,(1-z)*(1+w),2)
    for i,U in enumerate(L.U):
        for e in range(2):
            add('U%d%d'%(i,e),[t*sw(g) for j,g in L.O if j==e],W*U,2)
            add('W%d%d'%(i,e),[t*sw(g) for j,g in L.E if j==e],L.W[i],2)
        for j,Q in enumerate(L.W):
            add('P%d%d'%(i,j),[t],U*sw(Q),2)
    return blocks,coeff,goal
def entry():
    B,co,y=systemodd()
    co.append(y)
    print('terms',sum(map(len,co)),'cols',len(co),flush=True)
    keys=set()
    for g in co:
        assert g==sw(g) and g==rev(g)
        keys.update((int(z),int(w),int(t),int(v)) for (r,i,z,w,t,v),x in g.terms() if (z,t)<=(w,v))
    keys=sorted(keys);d=42;assert max(g.degrees()[1] for g in co)<=d
    print('shape',len(keys),len(co),d,flush=True)
    A=np.zeros((len(keys)+2,len(co),2,d+1),dtype=np.int64);ix={k:j for j,k in enumerate(keys)}
    for j,g in enumerate(co):
        for (r,i,z,w,t,v),x in g.terms():
            if (z,t)<=(w,v):
                assert abs(x)<2**51
                A[ix[(int(z),int(w),int(t),int(v))],j,r,i]=int(x)
    A[-2,0,0,0]=A[-2,-1,0,0]=1;A[-1,split(B[0][1]),0,0]=A[-1,-1,0,0]=1
    print('array',A.shape,abs(A).max(),flush=True)
    assert A.shape[1:]==(867,2,43) and sum(n for _,n in B)==96
    return A,B,keys
from flint import fmpz_mat as ZZ, nmod_mat
from math import gcd,lcm
from pathlib import Path
import math
prime=1000000007
rho=pow(2,(prime+1)//4,prime)
assert rho*rho%prime==2
def piv(A,p=prime):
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
def choose(A):
    p=prime
    M=(A[:,:,0,:]%p+(A[:,:,1,:]%p)*rho)%p
    G=M[:,:,-1]
    for i in range(M.shape[-1]-2,-1,-1):G=(1234*G+M[:,:,i])%p
    R=piv(G.T)
    assert len(R)==124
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
    assert len(q)==867 and len(set(p))==len(p) and max(p)<867 and min(p)>=0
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
def makechange(bl,vals):
 def vec(n,j,x):
    v=[0]*n; v[j]=1
    for l in x:v[abs(l)]+=(1 if l>=0 else -1)
    return v
 return {name:[(piv0,vec(dict(bl)[name],piv0,x)) for piv0,x in table.items()] for name,table in vals.items()}
rawc4={'A':{4:[-19],10:[-14,-19],7:[-11,-16,-20,21]},'B':{22:[-11,16],5:[11,-16],8:[-13,-19,23,-24,-25,-25],12:[-17,18,-23,24,25]},'C':{17:[-8,12],14:[-5,9,18,-19]}}
def step(F,bl,change,s=1,f=1):
 G=congruence(F,bl,change)
 cols,sl,diag,fac=basis(bl)
 flips={(name,i) for name,terms in change.items() for i,_ in terms}
 powers=[int((name,i) in flips)+int((name,j) in flips) for name,i,j in cols]+[0]
 F=np.zeros((*G.shape[:-1],(G.shape[-1]-1)*f+2*s+1),dtype=G.dtype)
 for j,a in enumerate(powers):
    F[:,j,:,s*a:s*a+G.shape[-1]*f:f]=G[:,j]
 return flat(F)
tailchange={name:{0:[]} for name in ('U00','W00','U01','W01')}
def ch5(bl):return makechange(bl,{**rawc4,**tailchange})
def ch6(bl):
 A=makechange(bl,{name:{j:[] for j in table} for name,table in rawc4.items()})
 X=[0]*26;X[0]=(6,4)
 for i,v in {9:1,10:-1,11:3,13:-7,14:-1,15:1,16:-10,17:-12,18:24,19:3,20:-1,21:1,23:3,24:2}.items():X[i]=v
 Z=[0]*20
 for i,v in {5:-3,6:-1,7:1,8:-3,9:10,10:1,11:-1,12:10,13:2,15:1,16:-1,19:-5}.items():Z[i]=v
 A['B'].append((9,X));A['C'].append((7,Z))
 return A
def changev(bl,values):
 out={}
 for name,items in values.items():
    out[name]=[]
    for i,kvs in items.items():
        vec=[0]*dict(bl)[name];vec[i]=1
        for j,v in kvs.items():vec[j]=v
        out[name].append((i,vec))
 return out
def ch7(bl):
    B={1:{3:-1,8:-1,11:-7,12:-2,13:7,16:26,17:10,18:-20,19:-4,20:1,21:-1,22:1,23:-2,24:-1,25:-4}}
    C={3:{4:-1,8:-2,12:9,17:-1},5:{8:6,9:-6,12:-20,14:-1,18:-1,19:6}}
    return changev(bl,{'B':B,'C':C,**{n:{0:{}} for n,m in bl if n[0] in ('U','W') or n=='P00'}})
def ch8(bl):
    return changev(bl,{'B':{12:{11:5,13:-7,16:-14,17:-5,18:10,19:3,22:1,23:1,24:-3,25:4}}})

def deformed(A,bl):
    F=flat(choose(A))
    for ch in [ch5,ch6,ch7,ch8]:
        F=step(F,bl,ch(bl),f=2 if ch==ch5 else 1)
        print('transformed',F.shape,flush=True)
    assert F.shape==(124,867,2,93)
    return F
def main():
    if not __debug__:raise SystemExit("Run without -O")
    data=json.loads((Path(__file__).resolve().parent/'seeds.json').read_text())
    A,bl,K=entry()
    for k in (12,24):
        x=data[str(k)]
        n,a,b=correct(evalk(A,k),bl,x['p'],x['q'])
        assert n==96
        print("PASS N =",2*k+1,"all original equations and",n,"positive minors",flush=True)
    assert len(compress(A))==124
    F=deformed(A,bl)
    x=data["0"];assert len(x['p'])==124
    n,a,b=correct(F[:,:,:,0],bl,x['p'],x['q'])
    assert n==96
    print("PASS origin rank 124 and",n,"positive minors",flush=True)
if __name__=='__main__':main()

"""Linear square example, all finite orders N >= 2, exact arithmetic only."""
import importlib.util as iu
from pathlib import Path
from hashlib import sha256
from math import comb,lcm,isqrt
import json
import numpy as np
from flint import fmpz_mat as ZZ
if not __debug__:raise SystemExit('Run without -O')
here=Path(__file__).resolve().parent
src=here/'all_odd.py'
assert sha256(src.read_bytes()).hexdigest()=='98dc2fad351e74a1d60695ad0f00347d528fbc803bf8db5b55d8fd27ea6108ac'
spec=iu.spec_from_file_location('odd',src)
odd=iu.module_from_spec(spec)
spec.loader.exec_module(odd)
base=odd.base
polyprod,up=odd.polyprod,odd.up
r,h,z,w,T,V,D,W,t,unit,sw,split=base.r,base.h,base.z,base.w,base.T,base.V,base.D,base.W,base.t,base.unit,base.sw,base.split

def profiles(par):
    """Generate blocks after A and B (par = k mod 2)."""
    L=base.index()
    E=[[f for j,f in L.E if j==i] for i in (0,1)]
    O=[[f for j,f in L.O if j==i] for i in (0,1)]
    J={}; M=N=None
    for i in (0,1):
        q=1-i*h
        U,S=(T,1+0*z) if not i else (z*T+D,z-T)
        a,b,c,d=[q*q-j*j*h*h for j in (1,2,3,4)]
        R1=z*h*S-q*U
        R2=3*h*z*R1-a*D*S
        R3=5*h*z*R2-b*D*R1
        R4=7*h*z*R3-c*D*R2
        J[1,i]=(q*q*unit-h*h*S*S)*D**4
        for j,(p,g) in enumerate([(a,R1),(b,R2),(c,R3),(d,R4)],1):
            J[j+1,i]=J[j,i]*p-(2*j+1)*h*h*g*g*D**(4-j)
        if i:
            m=(q*q*a*b*D**4*unit-2*h*h*(S*S*a*b*D**4+5*R2**2*D**2))*c*d-18*h*h*R4**2
            n=q*q*a*b*c*D**4*unit-2*h*h*(3*R1**2*b*c*D**3+7*R3**2*D)
            M=z*z*m+z*q*h*U*S*a*b*c*d*D**4
            N=z*z*n-z*q*h*U*S*a*b*c*D**4
    bl=[];co=[]
    def add(name,wt,vec):
        bl.append((name,len(vec)))
        for i,x in enumerate(vec):
            for j,y in enumerate(vec[:i+1]):
                f=t*t*wt*x*y
                co.append((f+sw(f))*(1+(i!=j)))
    def small(O):return [sw(f) for f in O[1][1:]]
    def large(O):return [sw(f) for f in O[0]]+[z*sw(f) for f in O[1][1:]]
    if par==0:
        add('m01',M*W,small(O))
        for m in (2,4):add('j%d1'%m,J[m,1]*W,large(O))
        for m in (1,3,5):add('j%d0'%m,J[m,0],small(E)[:1 if m==5 else 2])
        add('m11',N,small(E))
        for m in (2,4):
            for n in (1,3,5):add('j%d1j%d0'%(m,n),J[m,1]*sw(J[n,0]),[1])
            add('j%d1m11'%m,J[m,1]*sw(N),[1])
    else:
        assert par==1
        for m in (2,4):add('j%d0'%m,J[m,0]*W,small(O))
        add('m01',M*W,small(O))
        add('m11',N,small(E))
        for m in (1,3,5):add('j%d1'%m,J[m,1],large(E))
        for m in (2,4):
            for n in (1,3,5):add('j%d0j%d1'%(m,n),J[m,0]*sw(J[n,1]),[1])
        for n in (1,3,5):add('m01j%d1'%n,M*sw(J[n,1]),[1])
    return bl,co
def extend(par):
    bl,co=profiles(par)
    assert all(g==sw(g) and g==base.rev(g) for g in co)
    return bl,co
def lift(seed,cols):
    # The initial odd-order builder is retained through B only.
    b,entries,target=seed
    bl,terms=cols
    bl=b[:2]+bl
    L=entries[:split(22)+split(26)]+terms+[target]
    keys=set()
    for g in L:
        assert g==sw(g) and g==base.rev(g)
        keys.update((int(i),int(j),int(t0),int(v)) for (a,m,i,j,t0,v),x in g.terms() if (i,t0)<=(j,v))
    keys=sorted(keys);order={k:n for n,k in enumerate(keys)}
    degree=42
    X=np.zeros((len(keys)+2,len(L),2,degree+1),dtype=np.int64)
    for n,g in enumerate(L):
        assert g.degrees()[1]<=degree
        for (a,m,i,j,t0,v),x in g.terms():
            if (i,t0)<=(j,v):
                assert abs(x)<2**51
                X[order[int(i),int(j),int(t0),int(v)],n,a,m]=int(x)
    X[-2,0,0,0]=X[-2,-1,0,0]=X[-1,split(22),0,0]=X[-1,-1,0,0]=1
    return X,bl,keys

def select(A,n):
    p=base.prime
    M=(A[:,:,0,:]%p+(A[:,:,1,:]%p)*base.rho)%p
    G=M[:,:,-1]
    for i in range(M.shape[-1]-2,-1,-1):
        G=(1234*G+M[:,:,i])%p
    rows=base.piv(G.T)
    assert len(rows)==n
    return A[rows]
def first(bl):
    vals={n:v for n,v in base.rawc4.items() if n in ('A','B')}
    vals.update({name:{0:[]} for name,n in bl if n==5})
    return base.makechange(bl,vals)
def second(bl):
    A={4:{7:2},10:{7:1},
       8:{9:-1,11:7,12:-1,13:1,14:7,15:12,16:-3,17:-1,18:1,19:-3,20:-3,21:8}}
    B={8:{5:-1},12:{},22:{5:-1},
       9:{0:(6,4),10:-1,11:3,13:-7,14:-1,15:1,16:-10,17:-12,18:24,19:3,20:-1,21:1,23:3,24:2}}
    extra={name:{0:{}} for name,n in bl if n==5 or (n==1 and 'm' in name)}
    if 'j51' in extra:extra['j51']={0:{},2:{},4:{}}
    return base.changev(bl,{'A':A,'B':B,**extra})
def third(bl):
    B={1:{3:-1,8:-1,11:-7,12:-2,13:7,16:26,17:10,18:-20,19:-4,20:1,21:-1,22:1,23:-2,24:-1,25:-4}}
    return base.changev(bl,{'B':B})

def coefficients(F,ex,u,bit=96):
    # M(s) = diag(2^ex) F((s+1)/16) diag(u).
    # M = sum_l T_l(s) M_l ; exact shadow with sqrt(2) floored at bit 208.
    assert F.dtype==object or F.dtype==np.int64
    n,m=F.shape[:2]
    assert (n,m) in ((121,656),(123,671)) and F.shape==(n,m,2,91) and int(abs(F).max())<2**56
    assert max(ex)<=0 and min(ex)>=-48 and min(u)>=1 and max(u)<=144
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
def certify(F,bl,data):
    e,W,B,X=map(data.__getitem__,('ex','W','B','X'))
    n,m=F.shape[:2]
    assert e.shape==(n,) and W.shape==(m,n) and B.shape==(25,n,n) and X.shape==(31,m)
    u=factors(bl)
    W=ZZ(W.tolist());B=[ZZ(m.tolist()) for m in B]
    v=[ZZ(m[:,None].tolist()) for m in X]
    print('bounds',up([W]),up(B),up(v),flush=True)
    assert up([W])<(12<<24) and up(B)<(1<<55) and up(v)<(1<<62)
    M=[ZZ(m.tolist()) for m in coefficients(F,e,u)]
    print('M degree',len(M)-1,flush=True)
    P=[m*W for m in M]
    R=polyprod(B,P);den=1<<(96+24+30+1)
    for i in range(n):R[0][i,i]-=den
    n0=up(R)
    print('R',n0,den,flush=True)
    assert n0*4<den
    S=polyprod(B,polyprod(M,v));den=1<<(96+50+30+2)
    n1=up(S)
    print('S',n1,den,flush=True)
    assert n1*(1<<17)<den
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
    return (B@C.T)@X.astype(object),d*L**n*2**50
def checkX(X,bl,te=0):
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
            assert pos==X.shape[1]-1
        print('controls through',i,'/',L,'minors',cnt,flush=True)
    return True,cnt
def scale(name,i):
    if i==0 and name in ('A','B'):return 1
    if name=='A':
        return 12 if i in (4,8,10) else 4 if i in (1,2,3,5,6,7,12,17) else 1
    if name=='B':
        return 12 if i in (1,8,9,12,22) else 4 if i in (2,3,4,5,6,7,14,19,20,21) else 1
    if name in ('j11','j21','j31','j41','j51'):
        return 5 if i in (0,2,4) else 1
    if len(name)==6 and 'm' in name:return 8
    return 1
def factors(bl):
    return np.array([scale(name,i)*scale(name,j) for name,n in bl for i in range(n) for j in range(i+1)]+[1],dtype=np.int64)


def branch(par,system,seeds):
    n,m=121+2*par,656+15*par
    A,bl,keys=lift(system,extend(par))
    print('branch k mod 2 =',par,'columns',m,'blocks',bl,flush=True)
    assert A.shape==(657,m,2,43)
    assert sum(size for _,size in bl)==75+5*par
    assert len(base.compress(A))==n
    F=base.flat(select(A,n))
    del A
    count=0
    for k in range(12-par,64,2):
        data=seeds[str(k)]
        assert all(type(t)==int for t in data['p']+data['q'])
        assert len(data['p'])==n==len(F)
        Z=base.evalk(F,k)
        checks,_,_=odd.correct(Z,bl,data['p'],data['q'])
        assert checks==75+5*par
        print('PASS k =',k,'positive minors',checks,flush=True)
        count+=checks
    assert count==(1950,2160)[par]
    for ch in [first,second,third]:
        F=base.step(F,bl,ch(bl),f=2 if ch==first else 1)
        print('transformed',F.shape,flush=True)
    with np.load(here/('curve%d.npz'%par),allow_pickle=False) as file:
        data={k:file[k] for k in ('ex','W','B','X')}
    assert all(x.dtype==np.int64 for x in data.values())
    X=certify(F,bl,data)
    assert checkX(X,bl,2)==(True,(9300,9920)[par])
    print('PASS entire branch k mod 2 =',par,'including k >= 64',flush=True)

def main():
    seeds=json.loads((here/'seeds.json').read_text())
    assert set(seeds)=={str(k) for k in range(1,64)}
    for k in range(1,11):
        odd.one(k,None,None,seeds)
    # Only the A and B blocks and the common target are retained.
    system=base.systemodd()
    for par in [0,1]:
        branch(par,system,seeds)
    print('PASS all linear orders N >= 2; by substitution also all quadratic odd orders N >= 3')
if __name__=='__main__':main()


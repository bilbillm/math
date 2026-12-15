"""Independent SymPy replay of the finite identity. Run without -O."""
import json
from pathlib import Path
from sympy import QQ, sqrt, Rational
from sympy.polys.rings import ring
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
if not __debug__:
    raise RuntimeError('Run without -O: this checker uses assertions.')
K=QQ.algebraic_field(sqrt(2))
R,x,y,cx,cy,hx,hy=ring('x,y,cx,cy,hx,hy',K)
data=json.loads((Path(__file__).resolve().parents[1]/'frozen'/'bk-sharp-v1'/'gram.json').read_text())
orders={'main00':4,'main11':3,'main10':8,'EO0':2,'OE0':2,'EO1':2,'OE1':2,'EO01':1,'EO10':1,'EO11':1}
assert data.keys()==orders.keys()
mats={}
for name,size in orders.items():
    mat=[[K.zero for _ in range(size)] for _ in range(size)]
    assert len(data[name])==size*(size+1)//2
    for ix,(a,b) in enumerate(data[name]):
        i=next(i for i in range(size) if (i+1)*(i+2)//2>ix)
        j=ix-i*(i+1)//2
        mat[i][j]=mat[j][i]=K.from_sympy(Rational(a)+Rational(b)*sqrt(2))
    mats[name]=mat
    for k in range(1,size+1):
        det=DomainMatrix.from_rep(DDM([row[:k] for row in mat[:k]],(k,k),K)).det()
        coeff=det.to_list()
        a,b=(coeff[-1] if coeff else QQ.zero,coeff[-2] if len(coeff)>1 else QQ.zero)
        assert len(coeff)<=2
        if a+b>0 and a+2*b>0:
            sign=True
        elif a+b<=0 and a+2*b<=0:
            sign=False
        elif b>0:
            sign=(a>=0 or 2*b*b>a*a)
        else:
            sign=(a>0 and a*a>2*b*b)
        assert sign, (name,k)
    print(f'{name}: {size} exact positive leading determinants')
root2=K.from_sympy(sqrt(2))
d=2*(root2-K.one)**2
b=d/root2
assert d==6*K.one-4*root2
def U(z,c,h):
    cp,sp=c,z*h
    T=[h,h-c]
    for j in range(1,4):
        T.append((2*j+1)*T[j]-z*z*T[j-1])
    E=[z**4*(c-h),z**2*T[2],T[4]]
    O=[z**5*h,z**3*T[1],z*T[3]]
    one=cp**2+sp**2
    M=z**8*(one+c*h)*K.from_sympy(Rational(1,2))-z**8*h*h-5*E[1]**2-9*E[2]**2
    N=z**8*(one-c*h)*K.from_sympy(Rational(1,2))-3*O[1]**2-7*O[2]**2
    return (one,z**4*c,z**4*h,z**2*T[1],E,O,[M,M+N+9*E[2]**2],[N,M+N])
def expr(x,y,ux,uy):
    one,C,H,P,E,O,EE,OO=ux
    another,c,h,p,e,o,ee,oo=uy
    t=x*x-y*y
    b1=x*((H*c+C*h)*b+3*t*(H-P*(d+b))*p)
    z=[b1,t*O[0]*(e[1]+e[2]),t*(O[1]*e[0]+O[0]*e[1]),t*O[1]*e[1],
       t*O[1]*e[2],t*(O[2]*e[0]-O[0]*e[1]),t*O[2]*e[1],t*O[2]*e[2]]
    def form(key,v):
        mat=mats[key]
        return sum(v[i]*v[j]*mat[i][j] for i in range(len(v)) for j in range(len(v)))
    s=form('main10',z)
    s+=t*t*(EE[0]*form('EO0',o[1:])+EE[1]*form('EO1',o[1:])+OO[0]*form('OE0',e[1:])+OO[1]*form('OE1',e[1:]))
    s+=t*t*(EE[0]*oo[1]*mats['EO01'][0][0]+EE[1]*oo[0]*mats['EO10'][0][0]+EE[1]*oo[1]*mats['EO11'][0][0])
    a=C*c*d-(x*x+y*y)*H*h*(d/2)+3*t*t*P*p
    def w(v,w): return [t*(v[1]*w[0]-v[0]*w[1]),t*(v[2]*w[0]-v[0]*w[2]),t*(v[2]*w[1]-v[1]*w[2])]
    nonsym=form('main00',[a]+w(E,e))+form('main11',w(O,o))
    return nonsym,s
u,v=U(x,cx,hx),U(y,cy,hy)
nonsym,forward=expr(x,y,u,v)
nonsym2,reverse=expr(y,x,v,u)
assert nonsym==nonsym2
lhs=x**8*y**8*((x*x-y*y)**2+d*d)*u[0]*v[0]
rhs=nonsym+forward+reverse
assert rhs==lhs
print('PASS independent SymPy ring identity; nonzero support sizes target',len(lhs),'whole RHS',len(rhs),'base',len(nonsym),'ordered positive branch',len(forward))


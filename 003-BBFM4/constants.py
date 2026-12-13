"""Elementary rational bounds for proof.md. No external packages or floating point.

All decimal literals are passed to Fraction as strings. Standard bounds
3.14 < pi < 22/7 are checked with Machin's identity. For exp(-z) upper
bounds we take the reciprocal of a positive Taylor partial sum (z>0).
The first 120 terms suffice, even at large z; there is no underflow.
"""
from fractions import Fraction as F
from math import factorial, isqrt

checks = 0
def ck(ok, label):
    global checks
    if not ok:
        raise ArithmeticError(label)
    checks += 1

def atan_sum(r, q):
    return sum((-1)**i * r**(2*i+1)/(2*i+1) for i in range(q+1))
pL, pU = F("3.14"), F(22,7)
# Machin: pi = 16 atan(1/5) - 4 atan(1/239)
ck(16 * atan_sum(F(1,5), 7) - 4 * atan_sum(F(1,239), 6) > pL, "pi lower")
ck(16 * atan_sum(F(1,5), 6) - 4 * atan_sum(F(1,239), 7) < pU, "pi upper")

def exp_lo(z, n=120):
    if z < 0: raise ArithmeticError("invalid exp argument")
    return sum(F(z)**i/factorial(i) for i in range(n+1))
def exp_hi(z, n=40):
    z = F(z)
    if not 0 <= z < n+2: raise ArithmeticError("invalid exp argument")
    return exp_lo(z,n) + z**(n+1)/factorial(n+1)/(1-z/(n+2))
def em(z):
    return 1/exp_lo(z)
def cosdiff(z):  # lower bound for 1-cos(z), 0<=z<=2
    z=F(z)
    if not 0<=z<=2: raise ArithmeticError("invalid cosine argument")
    return sum((-1)**(i+1)*z**(2*i)/factorial(2*i) for i in range(1,5))
def t32(z):
    # Upper bound to z^(3/2); square root rounded upwards by integer arithmetic.
    z=F(z)
    return z * F(isqrt((z*10**12).__floor__())+1, 10**6)

N, K = 768, 32768
v1,v2,v3,v4=map(F,[".196",".104",".045",".017"])
for j,v in enumerate([v1,v2,v3,v4],1):
    E=exp_hi(j)
    ck(E/(1+E)**2>v, f"variance weight at {j}")
ck(F(K,2)>=16384,"variance floor")
# Section 4
Q=F(".20")
for z, p in [("2.5","1.30"),("1.8",".46")]:
    x=F(z)
    ck(Q*x**6 < (6*F(p)*(1-x*x/64))**2, "phase "+z)
ck(F("1.30")<pL/2,"phase below pi/2")
ck(1-F(".46")**2/2>F(".88"),"cosine")
x=F("1.8")
ck(1/(2*(1-x*x/32))<F(".56"),"product modulus")
ck(1-x*x/(12*16384)>F(".999"),"kernel bound")
I=sum((-F(".56"))**i*x**(2*i+3)/(factorial(i)*(2*i+3)) for i in range(8))
ck(I>F(".73"),"integrated Taylor polynomial")
ck(F(".999")*F(".88")*F(".73")>F(".64"),"main contribution")
tail=F(0)
for a,b,c,bound in [
    ("2.5","3.45",".40",".308"),("3.45","4.5",".331",".115"),
    ("4.5","5",".29",".024"),("5",None,".20",".093")]:
    a,c,bound=map(F,(a,c,bound))
    if b is not None:ck(F(1,2)-Q*F(b)**2/24>=c,"Taylor decay")
    ck(em(c*a*a)*(a/(2*c)+1/(4*c*c*a))<bound,"Gaussian integral "+str(a))
    tail+=bound
ck(tail==F(".540") and tail+F(".060")<F(".64"),"strict margin")
# Section 5
Vlo=(v4*N**3 + v2*(F(N,2)-1)**3 + v1*(F(N,4)-1)**3)/3
ck(Vlo>=8*N**2,"V lower")
ck(F(2,21)+F(1,6*N)+F(1,12*N*N)<F(".1"),"V upper")
ck(8*pL**2>25 and 2/pU**2>F(".2"),"Gaussian range")
ck(1-(3*pU/N)**2/6>=F(".99"),"sinc")
for j,low in [(1,".677"),(2,".177")]:
    ck(F(1,j)-F(1,2*N)-1/(F(".99")*pL)>=F(low),"Dirichlet short")
ck(v4*F(".677")+v2*F(".177")>=F(".029"),"short arc")
ck(sum(v*(F(1,j)-F(1,2*N)-F(1,12)) for j,v in ((1,v4),(2,v2),(4,v1)))>F(".09"),"long arc")
def term(z,c,d,b):
    # z^d * exp(-c*z) decreasing on [z,infinity)
    c=F(c)
    ck(c*z>F(d), "monotonic tail")
    return b*em(c*z)
total=term(N,".029","1.5",(6*pU)**3*t32(F(N,10))/3)
total+=term(N,".09","4.5",pU**3*t32(F(N**3,10))/3)
ck(total<F(".001"),"Section 5 tails")
# Section 6
ck(4/exp_lo(2)<F(".55"),"max j^2 v")
ck((F(4,3)+1600)/16384<=Q and 55*32<=16384,"m<10 moments")
ck(F(1,2)-(F(4,3)+16)*F(".64")**2/24>F(".2"),"small arc")
ck(F(".64")**2*16384>=25*100,"m<10 cutoff")
q=em(1)
ck(((1+q)/(1-q))**2<5 and ((1+q)/(1-q))**3<11,"ones bound")
ck(cosdiff(".64")>F(".19"),"one-coin decay")
J=F(K,5)
ck(term(J,".19","1.5",pU**3*t32(11*J)/3)<F(".001"),"m<1 tail")
# Section 7
ck(F(1,3)+F(1,20)<F(".4"),"large m mean")
ck(F(3,4)*K/10>2457 and 9*K>F("3.4")*290**2,"M bounds")
ck(2+F(1,10)+F(2,21)<F("2.2") and 3+F(2,21)<4,"W upper bounds")
b=[v1, v2*F(2,3),v3/3,v4/3]
for s,low in [(3,".276"),(4,".34")]:
    c=[b[i]-(b[i+1] if i<s-1 else 0) for i in range(s)]
    ck(sum(t*(i-F(".1"))**3 for i,t in enumerate(c,1))/3>F(low),"prefix variance")
W=F(".34")*290
ck((F(4,300)+16)/W<=Q and F(".55")/W<=F(1,32),"m>=10 moments")
ck(F(".64")**2*W>=25,"large m cutoff")
# Section 7.1
ck(cosdiff("1.92")/9>F(".148") and F(".148")*F(".276")>F(".040"),"arc 1")
ck(cosdiff("2")/4>F(".35") and F(".35")*v2*F(2,3)*F("1.9")**3/3>F(".055"),"arc 2")
ck(cosdiff("2")>F("1.4") and F("1.4")*v1*F(".9")**3/3>F(".066"),"arc 3")
ck(cosdiff("1.28")/4>F(".17") and F(".17")*v2*F(2,3)>F(".010"),"small m arc 1 and 2")
ck(F("1.4")*v1/8>F(".010"),"small m arc 3")
for low,c in [(".45",".088"),(".25",".010"),(".825",".160"),(".75",".140")]:
    ck(F(low)*v1>=F(c),"remaining arcs")
# Section 7.2
M=290; W=F("2.2")*M
total=sum(term(M,c,d,z**3*t32(W)/3) for c,d,z in [
    (".040","1.5",1),(".055","1.5",2),(".066","1.5",pU),
    (".088","1.5",4*pU),(".160","4.5",pU*M)])
ck(total<F(".056"),"large m tails")
M=2457; W=4*M
total=term(M,".010","1.5",(4*pU)**3*t32(W)/3)
total+=term(M,".140","4.5",(pU*M)**3*t32(W)/3)
ck(total<F(".015"),"small m tails")
print("PASS:",checks,"exact checks; core > 0.64, total negative contribution < 0.60")


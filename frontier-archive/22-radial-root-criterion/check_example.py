from fractions import Fraction as Q
F = lambda z: ((((2500000000*z-10100000000)*z-10788600000)*z-1701890000)*z+437431)
g = lambda z: (50000*z*z-101000*z-1)/210000
intervals = [
    (Q(-707,1000), Q(-705,1000), Q(457,1000), Q(46,100)),
    (Q(-196,1000), Q(-195,1000), Q(1028,10000), Q(1035,10000)),
    (Q(494,100), Q(495,100), Q(343,100), Q(346,100)),
]
previous = []
for i, (a,b,emin,emax) in enumerate(intervals,1):
    assert F(a)*F(b)<0
    assert (100000*a-101000)*(100000*b-101000)>0
    assert emin<min(g(a),g(b))<=max(g(a),g(b))<emax
    lo,hi=a+2*emin,b+2*emax
    assert 0<lo<hi and all(hi<a or lo>b for a,b in previous)
    previous.append((lo,hi))
    print(i,'signs',int(F(a)>0),int(F(b)>0),'y in',lo,hi)
assert intervals[-1][1]-2*intervals[-1][2]+Q(4,50000)<0
print('PASS exact endpoint signs, disjoint y ranges, and L0(4/3) obstruction')

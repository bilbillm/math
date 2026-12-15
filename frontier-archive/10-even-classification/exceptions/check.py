from itertools import product
def det(A):
    A=[list(r) for r in A];n=len(A);l=1
    for h in range(n):
        u=A[h][h]
        if u<=0: return False
        for i in range(h+1,n):
            for j in range(h+1,n):
                x,r=divmod(u*A[i][j]-A[i][h]*A[h][j],l);assert r==0;A[i][j]=x
        l=u
    return True
def test(N,M):
    K=[(i,d-i) for d in range(N+1) for i in range(d//2+1)]
    assert len(K)==len(M)
    V=dict(zip(K,M))
    def L(i,j):return V[tuple(sorted((i,j)))]
    cnt=0
    for m,a,b in product((0,1),repeat=3):
        idx=[(i,d-i) for d in range((N-m-a-b)//2+1) for i in range(d+1)]
        def f(i,j):
            return sum((-1)**(r+s)*L(i+m+r,j+s) for r in range(a+1) for s in range(b+1))
        A=[[f(i+p,j+q) for p,q in idx] for i,j in idx]
        if not det(A):return 0
        cnt+=len(A)
    return cnt
if __name__=="__main__":
    if not __debug__:raise SystemExit("Use Python without -O")
    for N,M,n,num,den in [(4,[70000,11101,6768,-100,5175,44,4369,28,16],25,1,700),(6,[100000000,9968133,5544121,-17000,4151589,3366,3450246,1672,1505,3015296,1292,1123,2712498,1143,963,897],49,17,100000)]:
        assert test(N,M)==n
        assert M[0]>0 and -M[3]*den==M[0]*num
        print('PASS order',N,n,'positive leading determinants')

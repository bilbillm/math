"""Independent integer checks for A137644. Python >= 3.9, no dependencies.
This file is optional: the formal proof does not import or trust it.
Usage: python audit.py [path/to/b137644.txt]
OEIS table: https://oeis.org/A137644/b137644.txt
"""
from math import comb, prod
from pathlib import Path
from sys import argv
from hashlib import sha256


def coeff(n):
    return [45*n*(n-1), -2*(157*n-66)*(n-1), 12*(-3*n*n+21*n-26),
            -2*(14*n+3)*(n-2), -4*(2*n-5)*(n-3)]


def P(n, k):
    return sum(c * prod((n-i)*(n-i-k) if i < j else (n+k-i)**2
                        for i in range(4))
               for j, c in enumerate(coeff(n)))


def Q(n, k):
    return -n*(n-1)*(
        9*k**5 + (133*n-129)*k**4 + (534*n**2-1468*n+693)*k**3
        + (982*n**3-4682*n**2+6215*n-1791)*k**2
        + (881*n**4-6228*n**3+14731*n**2-12746*n+2490)*k
        + (n-3)*(n-2)*(341*n**3-1628*n**2+2015*n-540))


def H(k):
    return 2*k*k*(2*k-1)


def D(n, k):
    return prod((n+k-i)**2 for i in range(4))


def paths(N):
    # Last step was (0,1), (0,2), (1,0), or (1,1), respectively.
    prev = [0]*(N+1)
    ans = []
    for i in range(N+1):
        row = [0]*(N+1)
        for j in range(N+1):
            row[j] = ((i == j == 0) + (row[j-1] if j else 0)
                      + (row[j-2] if j >= 2 else 0)
                      + prev[j] + (prev[j-1] if j else 0))
        ans.append(row[i])
        prev = row
    return ans


def main():
    if not __debug__:
        raise RuntimeError("Run without -O; assertions are required.")
    # The residual polynomial has degree at most 10 in n, 8 in k.
    for n in range(11):
        for k in range(9):
            assert ((n-k)*(n+k-3)**2*Q(n,k+1)-H(k)*Q(n,k)
                    == P(n,k)), ("certificate",n,k)
    print("Certificate: 11 x 9 interpolation grid passed.")
    N = 500
    a = paths(N)
    assert a[:6] == [1,3,16,95,591,3780]
    # Evaluate the original binomial sum, not a recurrence implementation.
    rows = []
    for n in range(N+1):
        row = [comb(n+k,k)*comb(n+k,n-k) for k in range(n+1)]
        assert sum(row) == a[n], ("paths",n)
        if n <= 120:
            rows.append(row + [0]*(122-len(row)))
    print("Binomial sum vs lattice paths: all 501 indices 0..500 passed.")
    for n in range(4,N+1):
        assert sum(c*a[n-j] for j,c in enumerate(coeff(n))) == 0, ("rec",n)
    print("Proposed recurrence: all 497 indices 4..500 passed.")
    for n in range(4,121):
        partial = 0
        for k in range(n+2):
            assert D(n,k)*partial == H(k)*Q(n,k)*rows[n][k], ("prefix",n,k)
            partial += sum(c*rows[n-j][k] for j,c in enumerate(coeff(n)))
    print("All prefixes for 4 <= n <= 120 passed, including both endpoints.")
    for m in range(N-1):
        value = 0
        for i, poly in enumerate([[48,-90,-12],[-496,72,-146,-28],
                                  [45,-314,-36,-28,-8]]):
            for shift,c in enumerate(poly):
                if m >= shift:
                    j = m-shift
                    value += c*prod(range(j+1,j+i+1))*a[j+i]
        assert value == 0, ("ode",m)
    print("ODE: coefficients of degrees 0..498 passed.")
    if len(argv) == 2:
        raw = Path(argv[1]).read_bytes()
        print("Table SHA-256:", sha256(raw).hexdigest())
        values = [tuple(map(int,line.split())) for line in raw.decode().splitlines()
                  if line.strip() and not line.lstrip().startswith("#")]
        assert values[:N+1] == list(enumerate(a)), "OEIS table mismatch"
        print("OEIS b137644.txt: all 501 entries 0..500 match.")
    else:
        print("OEIS table not supplied; external comparison skipped.")


if __name__ == "__main__":
    main()


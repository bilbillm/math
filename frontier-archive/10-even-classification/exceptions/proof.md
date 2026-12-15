# The exceptional even orders in the Baldi–Kočvara box example

Private AI-assisted proof supplement, 15 December 2026. Same ordinary quadratic module and degree convention as [Baldi–Kočvara, §3.2, Problem 6, (10)](https://arxiv.org/html/2612.07255v1#S3.SS2). Their table begins at order 3 and its discussion reports agreement for even orders starting at 8; it does not give the dual witnesses below.

Write \(u=1-X^2,\ v=1-Y^2\) and \(e_N\) for the infimum of \(a\ge0\) such that \(uv+a=\sigma_0+u\sigma_1+v\sigma_2\), with each \(\sigma_i\) a sum of squares and each whole term of degree at most \(2N\). The proposed positive error at even \(N=2k\) is \(a_N=[4s^2(s^2-1)]^{-1}\), \(s=(1+\sqrt2)k-1\). Then
\[
 e_2=a_2=\tfrac18,\qquad e_4\ge1/700>a_4,\qquad e_6\ge17/100000>a_6.
\]
These are strict discrepancies, not evaluations of the exact optima at 4 and 6. Combined with the separate upper/lower proof for all even \(N\ge8\), this decides precisely which even orders \(N\ge2\) obey the proposed expression.

## Order two

Use the identity
\[
 uv+\tfrac18=\tfrac12(3/2-X^2-Y^2)^2+\tfrac12X^2u+\tfrac12Y^2v .
\]
For the converse, set \(L(1)=1\), \(L(X^2)=L(Y^2)=L(X^4)=L(Y^4)=3/4\), \(L(X^2Y^2)=3/8\), and annul monomials with an odd exponent. The moment matrix on \(1,X^2,Y^2\) has Schur complement \(\tfrac3{16}\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)\) at its upper-left entry. Other parity blocks on \(X,Y,XY\) are nonnegative scalars. The localizing matrix for \(u\) on \(1,X,Y\) is diagonal with entries \(1/4,0,3/8\); use symmetry for \(v\). Thus \(0\le L(uv+a)=-1/8+a\) on any admissible certificate.

## Orders four and six

Specify a symmetric linear functional by annihilating monomials odd in either \(X\) or \(Y\), and giving \(M_{ij}=D L(u^i v^j)=M_{ji}\) for \(0\le i\le j,\ i+j\le N\). This is a basis prescription since \(u,v\) are invertible affine changes of \(X^2,Y^2\). List the entries in order of increasing \(i+j\), then increasing \(i\), and take \(D=M_{00}\).
* \(N=4\): \((70000,11101,6768,-100,5175,44,4369,28,16)\).
* \(N=6\): \((100000000,9968133,5544121,-17000,4151589,3366,3450246,1672,1505,3015296,1292,1123,2712498,1143,963,897)\).

For \(m,a,b\in\{0,1\}\), index a matrix by nonnegative pairs \((i,j)\) with \(i+j\le\lfloor(N-m-a-b)/2\rfloor\). Its \(((i,j),(p,q))\) entry is
\[
  \sum_{\alpha=0}^a\sum_{\gamma=0}^b
   (-1)^{\alpha+\gamma} M_{i+p+m+\alpha,\ j+q+\gamma}.
\]
These eight matrices are positive definite: the attached elementary integer checker verifies all 25 and 49 leading principal determinants, respectively, by fraction-free elimination. Indeed each entry is \(D L(u^m(1-u)^a(1-v)^b u^{i+p}v^{j+q})\). Splitting a square row into four parities under the independent sign changes, its parity pieces have the form \(X^aY^b p(u,v)\), and mixed products vanish under \(L\). Thus the matrices certify nonnegativity of \(L\) on all degree-admissible squares for \(m=0\), and on all \(u\) times admissible squares for \(m=1\). The \(v\)-case holds by symmetry. No duality assumption is required.

It follows from \(0\le L(uv+c)=M_{11}/D+c\) that \(e_N\ge-M_{11}/D\). Finally \(1/a_4=416+272\sqrt2>700\) and \(1/a_6=3000+2064\sqrt2>100000/17\), both immediate from \(\sqrt2>7/5\). This proves the claims. The numerical search for the two tables is not a dependency of verification; standard Python 3 suffices to run `python3 -B check.py` with assertions enabled. This is not a Lean proof or peer review.

# Square-root dependence on progression length in the signed B22 problem

**Research note 83.** 16 December 2026 UTC. AI-assisted paper draft.

On any one arithmetic progression of \(L\)
targets in \([N,2N]\), the original separated
B22 integrals have squared sum at most
\(N^{7/3}+N^{15/8}\sqrt L\), up to an
arbitrarily small power. This includes the
bilateral Vaughan weight, both physical
cutoffs, moving arcs and the unit gcd class.
For ordinary binary Goldbach and also for the
short weights of Note 82r1, the analogous
bound on squared discrepancies is
\(N^{7/3}+N^{19/10}\sqrt L\).
We use the external primitive Dirichlet
critical-line theorem [D].

The two \(7/3\) ranges go up to progression
lengths \(N^{11/12}\) and \(N^{13/15}\),
respectively. They are not bounds for arbitrary
subsets of these cardinalities. The power of
\(L\) is an upper bound, not asserted sharp.

## 1. The signed integrals

Take all target integers \(N\le n\le2N\)
with \(N\) sufficiently large. Write \(\mathcal P\)
for an arithmetic progression of \(L\) distinct
such integers. Intervals of consecutive integers
are included. We write \(\lesssim\) for a bound
with factor \(O_\epsilon(N^\epsilon)\) for
every fixed \(\epsilon>0\), also allowing
dependence on fixed complexity bounds. Use
the circle with unit mass,
\(e(x)=\exp(2\pi i x)\), and let \(\|x\|\)
be the distance to an integer.

Recall the exact target of [G] (Note 66).
Use the von Mangoldt and Möbius functions
\(\Lambda,\mu\), divisor count \(\tau\), and put
\[
 \begin{split}
 U_n&=\lfloor n^{1/16}\rfloor,\quad
 Q_n=\lfloor n^{1/3}\rfloor,\quad
 \gamma_n=256 Q_n\lfloor\log_2(n+2)\rfloor^2/n,\\
 D_{n,a}&=\sqrt{U_n\lfloor n^{111/256}\rfloor/a},
 \qquad \alpha_n(a)=-\sum_{r\mid a,\ r\le U_n}\mu(r).
 \end{split}
\]
Let \(J_n\) be the indicator outside the arcs
of radii \(\gamma_n/q\) about reduced fractions
of denominator \(q\le Q_n\).
Use either of
\[
        R_{n,a}=\Lambda,\qquad
        R_{n,a}=\mu_{>D_{n,a}}*\Lambda_{>D_{n,a}}*{\bf1}
\]
with Dirichlet convolution, constant function
one and strict truncations. Choose independently
on the two sides. For \(n^{1/4}<a,b\le Q_n\)
define
\[
 T_n(a,b)=\int J_n(x)e(-nx)
   \sum_{U_n<k\le n/a}R_{n,a}(k)e(akx)
   \sum_{U_n<j\le n/b}R'_{n,b}(j)e(bjx)\,dx.                     \tag{1}
\]
In particular the zero offset is present.
Write \(S,M,V\) for
\[
             \sum_{a,b}^{*}\alpha_n(a)\alpha_n(b)T_n(a,b)
\]
when zero, one, two sides respectively have
the convolution weight. The star retains
**all** ordered pairs in the label range with
\(|\log(b/a)|>(1+\log n)^{3/50}\).

**Theorem 1.** With [D],
\[
    \sum_{n\in\mathcal P}
             (|S(n)|^2+|M(n)|^2+|V(n)|^2)
                \lesssim N^{7/3}+N^{15/8}\sqrt L .             \tag{2}
\]
The same holds with the complementary ratio
cut, or with no ratio cut. The result gives
the \(7/3\) exponent when \(L\le N^{11/12}\).
For \(L\le N^{1-\eta}\) it saves
\(\min(1/24,\eta/2)\) at \(19/8\) before the
arbitrarily small power loss.

We give the stronger version with all gcd tests.
Parentheses denote gcd, brackets lcm. Use
\(\mathfrak c=(r,h,j)=((a,b),(a,n),(b,n))\).
For each class, each label on each side has
a list of records, allowed to depend on \(N\)
and the entire class. Each record has one
activity interval of targets, a complex
coefficient and a vector of fixed dimension.
Write \(u_i,x_i\) and \(v_k,y_k\) on the two
sides, keeping class and label implicit. List
sizes are polynomial in \(N\);
\(\sum_i|u_i|\le(\tau(a)\log(2N))^C\),
likewise on \(b\). In each coordinate the
distinct values of \(x_i+y_k\) lie in
\([-C\log(2N),C\log(2N)]\) with spacing at
least \(N^{-C}\), on the full lists of a
class. All complexity constants are fixed.
Put
\[
 Z_{n;\mathfrak c}=
  \sup_{\mathcal B}\left(\sum_{B_0\in\mathcal B}
  \left|\sum_{a,b\ {\rm in\ class}} T_n(a,b)
      \sum_{\substack{i,k\ {\rm active}\\ x_i+y_k\in B_0}}
            u_i v_k\right|^2\right)^{1/2}.                       \tag{3}
\]
Use any finite family of disjoint boxes
(products of intervals with arbitrary endpoint
conventions) at each target and class. In
particular there is no absolute sum over
individual label pairs in this convention.

The right side of (2) still bounds
\(\sum_{n\in\mathcal P}(\sum_{\mathfrak c}
 Z_{n;\mathfrak c})^2\).
For fixed dyads \(a\sim A,\ b\sim B\)
(half-open, factor two), set
\[
        W_A(X)=N^{7/3}+\frac{N^2}X\sqrt{\frac LA}
                    \qquad (X\ge1).
\]
On these dyads we have
\[
 \sum_{n\in\mathcal P}
      \left(\sum_{\mathfrak c:\ [r,h,j]\ge X}
                  Z_{n;\mathfrak c}\right)^2
                    \lesssim \sqrt{W_A(X) W_B(X)}.              \tag{4}
\]
This implies the preceding bounds by taking
\(X=1\), using \(A,B\gg N^{1/4}\), then adding
dyads by the triangle inequality. For (2)
take the short divisor terms as records,
active from \(n=r^{16}\) for \(r\mid a\),
and the ratio coordinate \(\log(b/a)\).
Use the two orientations separately. The same
estimates include the marking and actual
amplitude tests of [C], Section 7, by using
those records directly. No pointwise deletion
error is being used.

## 2. Ordinary and weighted prime counts

Use the physical discrepancy of [W] (Note 82r1).
To avoid confusion with (1), use now all
labels \(1\le a,b\le(4N)^{1/3}\). Define
\[
 \begin{split}
 \mathfrak S(z)&=\prod_{p\mid z}\frac p{p-1}
              \prod_{p\nmid z}\left(1-\frac1{(p-1)^2}\right),\\
 H_{a,b}(n)&=\begin{cases}
 g\mathfrak S(abn/g^3)/(ab)&(a,n)=(b,n)=g=(a,b),\\
 0&\text{otherwise},
 \end{cases}\\
 D_{a,b}(n,I)&=\sum_{\substack{ak+s b j=n\\ak\in I\\1\le b j\le4N}}
                  \Lambda(k)\Lambda(j)-|I|H_{a,b}(n).
 \end{split}                                                       \tag{5}
\]
The products are over primes, \(s=\pm1\),
\(I\subset\{x\in[1,4N]:s(n-x)\in[1,4N]\}\)
is an interval and \(|I|\) its length. Either
\(\Lambda\) may be restricted to primes. Use
fixed records as in Section 1, but now one
list per label without any gcd-class selection.
Write
\[
 {\cal D}(n)=\sup_{\mathcal I}
 \left(\sum_{I\times B_0\in\mathcal I}
 \left|\sum_{a,b}D_{a,b}(n,I)
       \sum_{\substack{i,k\ {\rm active}\\x_i+y_k\in B_0}}
                           u_i v_k\right|^2\right)^{1/2}.
\]
Here \(\mathcal I\) is a finite family of
pairwise disjoint products of the indicated
intervals and boxes, chosen at that target.

**Theorem 2.** With [D],
\[
     \sum_{n\in\mathcal P}{\cal D}(n)^2
              \lesssim N^{7/3}+N^{19/10}\sqrt L .               \tag{6}
\]
One may maximize over the sign and the two
weight types on either side at each target.
On a fixed dyad pair the right side can be
replaced by \(\sqrt{W_A(1)W_B(1)}\).
In particular, for the ordinary ordered
Goldbach error,
\[
     \sum_{n\in\mathcal P}
       \left|\sum_{k=1}^{n-1}\Lambda(k)\Lambda(n-k)
                   -n\mathfrak S(n)\right|^2
             \lesssim N^{7/3}+N^{19/10}\sqrt L .                \tag{7}
\]
Indeed use label one alone, \(s=1,\ I=[1,n-1]\).
Replacing \(n-2\) by \(n\) in that prediction
costs \(\lesssim1\) per target.

The \(7/3\) range for (6)–(7) is \(L\le N^{13/15}\).
The right side of (7) saves a power over the
whole-range exponent \(19/8\) when
\(L\le N^{19/20-\epsilon_0}\) for fixed
\(\epsilon_0>0\). For longer lengths the
earlier nonquantitative saving [A], Theorem 1,
for \(L\le N^{1-\eta}\) in \((N,2N]\) is
still relevant. In particular we do **not**
use (7) at \(L\asymp N\) to claim a new
ordinary whole-interval estimate.

## 3. A folded fourth moment

Put
\[
 \lambda_N(x)=\min_{q\ge1}(q+N\|qx\|),\qquad
 \mathfrak d_N=\{x : \lambda_N(x)\ge N^{1/3}/10\}.
\]
We allow bounded constant factors in dyad
limits below. Consider the wave
\[
      F(x)=\sum_{\substack{a\sim A,\ k\sim P\\
                      k\in I',\ ak\in K}}
                     u_a\Lambda(k)e(akx)                         \tag{8}
\]
with \(1/2\le A\ll N^{1/3},\ AP\ll N\),
\(K\subset[1,4N]\) and \(I',K\) intervals.
The coefficients are of size \(\lesssim1\).
We use the estimates of [S], Section 2,
in the range of [W], Section 2. For
\(P\ge A\), \(1\le q\ll N\) and
\(|\beta|,b\le1\), split \(F(h/q+\beta)\)
at every \(h\bmod q\) into principal and error
parts. With \(q'=q/(h,q)\) their bounds are
\[
 \begin{split}
       |{\rm main}|&\lesssim N/[q'(1+N|\beta|)],\\
       \sum_{h\bmod q}|{\rm err}|^2&\lesssim N(A+q(1+N|\beta|)),\\
       \sum_{h\bmod q}\int_{-b}^b|{\rm err}|^2\,d\beta
                          &\lesssim A+q(1+Nb) .
 \end{split}                                                       \tag{9}
\]
Here \(0<b\le1\). The same holds for derivatives
divided by \(N\). The harmless extension to
\(A\ge1/2\) rather than \(A\ge1\) affects only
a possible singleton. For \(P<A\) use
\(|F|\lesssim N^{2/3}\). In all cases
\(\int|F|^2\lesssim N\) by divisor multiplicity.
These local estimates use [D].

For \(1\le Y\le2N,\ 1\le d\le 4N/Y\) with
\(d\) integral, divide the circle into
\(\lceil Y\rceil\) equal half-open cells
\(\mathcal J_Y\). Define
\[
        {\cal V}_{d,Y}(f)
           =Y\sum_{J\in\mathcal J_Y}
                 \left(\int_{dx\bmod 1\in J}|f(x)|^2\,dx\right)^2 .
                                                                    \tag{10}
\]
In the condition under the integral \(dx\)
means \(d\) times \(x\). Its fourth root is
a norm, and \({\cal V}_{d,Y}(f)\le\int|f|^4\)
by Cauchy, since multiplication by \(d\)
preserves measure.

**Proposition 3.** For (8), with [D],
\[
     {\cal V}_{d,Y}({\bf1}_{\mathfrak d_N}F)
        \lesssim N^{7/3}
            +N^2\min\{\sqrt{Y/A},N^{-1/10}\sqrt Y\}.             \tag{11}
\]
The two bounds in the minimum use the same
count, with different choices of grouping.
The term \(N^{7/3}\) includes the cost of
small values of the wave. The proof in
Sections 4–6 will also give a more flexible
test on any retained grouping.

## 4. Occupancy and local counting

It suffices to consider \(Y>N^{1/3+\epsilon_0}\)
and levels \(H\le |F|<2H\) in \(\mathfrak d_N\)
with \(H>N^{2/3+\epsilon_0}\), for a fixed
arbitrarily small \(\epsilon_0>0\).
Indeed (10) costs at most \(Y(\int|F|^2)^2\)
and the smaller values cost at most
\(\lesssim N^{7/3+2\epsilon_0}\) by the fourth
moment bounded by the squared cap times Parseval.
The norm triangle inequality costs logarithms
over levels. We let \(\epsilon_0\) be sufficiently
small relative to the desired exponent loss.

Put \(T=N/Y\) and \(U=H^2/N\); factors bounded
above and below by absolute constants are harmless
even when \(T<1\). Take a maximal \(1/N\)-separated
set on the level. Every point comes within
\(1/N\) of a representative. Its multiple by \(d\)
is then within \(4/Y\) of the representative's
multiple. Hence the level cost in (10) is at
most
\[
                 \ll Y U^2\sum_{J\in\mathcal J_Y} n_J^2,
\]
where \(n_J\) counts representatives with
multiple in \(J\); to see this, enlarge by
boundedly many neighboring cells and use Cauchy.
Select cells with a common dyadic occupancy
\(\Omega\le n_J<2\Omega\). Write \(\Theta\)
for their representatives, \(R=|\Theta|\),
and \(\mathcal X\) for their cell centers.
We need to estimate, up to logarithms,
\[
              E=Y R\Omega U^2,\qquad
         |\mathcal X|\asymp R/\Omega,\quad \Omega\ll T .        \tag{12}
\]
The last bound follows by separation on the
\(d\) preimage intervals of a cell since
\(d\ll T\). Assume \(R>0\).

The following estimates on these representatives
hold before any factor selection:
\[
 \begin{split}
 RU&\lesssim N,\qquad
                  \lambda_N(x)\gtrsim U\quad(x\in\Theta),\\
 \#\{x\in\Theta:\|q x\|\lesssim W/N\}
        &\lesssim W/U
          \qquad (1\le q\lesssim W,\ 1\lesssim W\lesssim N).
 \end{split}                                                       \tag{13}
\]
The first bound follows from the large sieve
and Parseval. For the second apply (9) at a
minimizing denominator: the principal part
is \(\lesssim N^{2/3}\), and \(A\ll N^{1/3}\)
is below \(U\) by a power. For the third,
a nonempty test has \(W\gtrsim U\). Use the
integrated estimate of (9) and local Sobolev
on intervals of length \(\asymp1/N\) at the
representatives; for fixed \(h\) they have
bounded overlap and fit in displacements
\(\lesssim W/(qN)\). The principal terms on
the sampling intervals remain
\(\lesssim N^{2/3}\) since the height changes
by at most constant factors there. The same
reasoning applies to the normalized derivative.
Thus each counted representative uses
\(\gg H^2/N\) of the squared error integral
including the derivative, whereas the total is
\(\lesssim A+W\). If the radius reaches one,
use \(R\lesssim N/U\) when \(W\gtrsim N\).
Subpower enlargements in (13) can always be
absorbed by enlarging the budget; if
\(q\) exceeds the constant multiple of \(N\)
in (9), use the same trivial bound.

For the coarse centers this implies
\[
 \begin{split}
     \lambda_Y(X)&\gtrsim U/T\qquad (X\in\mathcal X),\\
 \#\{X'\in\mathcal X:\|q X'\|\lesssim W/Y\}
          &\lesssim \frac{TW}{\Omega U}
             \qquad(1\le q\lesssim W,\ 1\lesssim W\lesssim Y).
 \end{split}                                                       \tag{14}
\]
Indeed for each \(x\) over \(X'\),
\(\|qd x\|\le\|qX'\|+O(q/Y)\).
For the first bound minimize with \(q\)
at \(X\), testing \(qd\) at \(x\). For the
second, apply (13) with denominator \(qd\),
budget \(O(TW)\) up to subpowers, and divide
by the lower occupancy \(\Omega\).

## 5. A collision bound at the folded scale

Take any bilinear expression retained in
the following sense:
\[
  RH\lesssim\left|\sum_{x\in\Theta} z_x
           \sum_{m\asymp M,\ k\ll B} a_m b_k e(mkx)\right|,
 \quad |z_x|\le1,\quad |a_m|,|b_k|\lesssim1,\qquad
          M B=X_0\ll N.                                          \tag{15}
\]
Here \(m,k\) are positive integers, \(M,B\gg1\);
length constants are fixed and the coefficients
are common to all observations. In this section
suppose \(M/Y\) is small by a fixed power of \(N\).
In particular this holds for \(M\ll N^{1/3}\).
We will show
\[
               E\lesssim N X_0(M+\sqrt{Y/M}).                   \tag{16}
\]
We retain the dependence on \(X_0\), even when
the effective product length is much shorter
than \(N\).

Split (15) by \(r=(m,d)\) and keep one term
using the divisor bound. Retention still holds.
By Cauchy in \(k\) and a nonnegative majorant
at length \(N/M\) for its range, we get
\[
     \#\{x,x',m,m':\|mx-m'x'\|\ll M/N\}
                       \gtrsim \frac{R^2 U M^2}{X_0}.           \tag{17}
\]
In this count the observations are in \(\Theta\)
and both labels are of size \(M\) with gcd
\(r\) against \(d\). Indeed
\(\sum_k|b_k|^2\lesssim B\). In the other
factor majorize by \(\Phi(kM/N)\) on all integer
\(k\), where \(\Phi\) is nonnegative Schwartz
with compact Fourier support and at least one
on the required fixed compact interval. One
can square the modulus of a rescaled bandlimited
bump. Poisson summation gives cost
\(O(N/M)\) per counted tuple and zero outside.
Thus \(R^2H^2\) is bounded by a subpower times
\(BN/M\) times the count, proving (17).

Put \(P_0=M/r,\ B_c=Y/P_0\). Each tuple gives
a coarse collision
\[
      p,p'\asymp P_0,\quad X,X'\in\mathcal X,\qquad
                      \|pX-p'X'\|\ll 1/B_c,                     \tag{18}
\]
where \(m=r p,\ m'=r p'\). Multiply the
contact in (17) by \(d/r\) and use the
cell errors. There are \(O(\Omega r)\)
fine tuples per coarse collision. In fact
fix one of the \(O(\Omega)\) choices of \(x\).
For two choices of \(x'\) their difference
\(z\) satisfies
\(\|d z\|\ll1/Y,\ \|m'z\|\ll M/N\).
The two nearest integers cross-multiply exactly
since \(M/Y+d M/N=o(1)\). Hence \(z\) is
within \(O(1/N)\) of a multiple of \(1/r\)
by \((d,m')=r\) and the second approximation.
Use separation. In particular the number of
coarse collisions, now allowing all integer
labels at the indicated scale, is at least
\[
                       \gtrsim\frac{R^2 U M^2}{X_0\Omega r}.     \tag{19}
\]
The shorter label in (18) will pay for the
factor \(r\); ignoring the change in its length
could lose a power.

For a fixed \(X,X'\) consider the lattice
\[
          (p,p',pX-p'X'-j)\qquad (p,p',j\in\mathbb Z)
\]
in the centered box with radii large fixed
multiples of \(P_0,P_0,1/B_c\).
Select the rank and a dyadic count \(K\)
of **all** its points in the box so that
(19) persists. Only logarithmically many choices
are needed. We have
\(K\gg\max(1,P_0^2/B_c)\) by averaging the
count on translates of the half-size box and
subtracting one point. In rank three the
matching upper bound holds by the full-rank
volume bound, as in [Z], Lemma 3.1.
In that case (19) gives
\[
  \frac{R^2 U M^2}{X_0\Omega r}
       \lesssim (R/\Omega)^2 P_0^3/Y,\qquad
  U\Omega Y\lesssim X_0 M/r^2 .
\]
Thus \(E\lesssim N X_0 M/r^2\) by (13).

In ranks one and two take a primitive normal
as in [Z], Lemma 3.2 and [A], (18). Its integer
coordinates can be written \(h_1,-h_2,-q\)
in the original \((p,p',j)\) coordinates, with
\[
 \begin{split}
   &1\le q\ll Z,\quad |qX-h_1|,|qX'-h_2|\ll Z/Y,\\
   &p h_1-p'h_2=qj,\qquad (q,h_1,h_2)=1,\qquad
 Z=\begin{cases}
       P_0\sqrt{B_c/K}&\text{rank one},\\
       P_0^2/K&\text{rank two}.
    \end{cases}
 \end{split}                                                       \tag{20}
\]
For rank one scale by
\(\operatorname{diag}(1/P_0,1/P_0,B_c)\).
The primitive generator has length \(O(1/K)\).
The perpendicular lattice in the dual has area
\(O(P_0^2/(B_c K))\): extend the generator to a
basis and take the cross product of the two
other dual vectors. Thus there is a nonzero
dual vector of length \(O(P_0/\sqrt{B_c K})\),
of the form
\((P_0(h_1-qX),P_0(qX'-h_2),q/B_c)\).
In rank two the bounds on the cross product of
a basis of the saturated plane lattice follow
from projection: each nonzero component is a
covolume and its projection is injective, so
the corresponding area divided by \(K\)
bounds it up to constants. The bounds on the
errors in (20) tend to zero by a power in both
cases; in rank two use
\(P_0/(B_c K)\ll\min(P_0/B_c,1/P_0)
 \ll B_c^{-1/2}\).
Therefore \(q\ne0\), and we can change sign
and reduce.

Here is the count for **integer**, not
necessarily prime, labels. At fixed \(X\)
the number of possibilities for \(q\) is
\[
 \lesssim
 \begin{cases}
         P_0/K&\text{rank one},\\
         P_0&\text{rank two}.
 \end{cases}                                                       \tag{21}
\]
Indeed \(b=(q,h_1)\) divides \(p'\), by
primitivity in (20). In rank one it even
divides the second coordinate of the primitive
line generator, which is nonzero and
\(O(P_0/K)\), since the line contains an actual
collision. In rank two we have \(b\ll P_0\).
For each \(b\), after division, count the
primitive pairs with positive first coordinate
in the lattice
\((z,Y(zX-h))\) in a box of radius \(O(Z/b)\).
There are \(O(1+Z^2/(b^2Y))\), by the
volume bound in rank two or uniqueness in rank
one. Sum over \(b\) and use
\(Z^2/Y=P_0/K\) in rank one and
\(Z^2/Y=P_0^3/(B_c K^2)\ll P_0\)
in rank two, the latter by the lower bound on
\(K\). This proves (21).

By (14), for each such \(q\) there are
\(\lesssim TZ/(\Omega U)\) possibilities for
\(X'\), since \(Z\ll Y\). If \(D\) denotes
the applicable count in (21), then (19)
implies
\[
 \frac{R^2 U M^2}{X_0\Omega r}
       \lesssim \frac R\Omega K D\frac{TZ}{\Omega U},
 \qquad
 E\lesssim \frac{N X_0 r}{M^2} K D Z .                           \tag{22}
\]
In rank one this is
\(\lesssim N X_0\sqrt{Y/(Mr)}\);
in rank two it is \(\lesssim N X_0 M/r^2\).
This and the full-rank bound prove (16).

## 6. Two choices of grouping

Use \(z_x=\overline{F(x)}/|F(x)|\). First
apply (16) with \(M=A,\ B=P,\ X_0=AP\).
For (15), separate the test on \(ak\) by
truncated Perron, keeping \(I'\) on \(k\).
On this and the subsequent applications, a
bound on a positive integer product can be
placed at a half-integer. Use real part
\(1/\log N\) and truncate at \(N^{100}\).
The possible products including all dyadic
enlargements are \(O(N)\). Thus the individual
errors are \(O(N^{-90})\), since the least
absolute logarithmic distance is \(\gg1/N\).
The factors separate with bounded size and
logarithmic total mass. Interval tests use
differences, with trivial or empty conditions
handled directly. The triangle inequality gives
a retained expression. Therefore
\[
           E\lesssim N^{7/3}+N^2\sqrt{Y/A}.                    \tag{23}
\]

For the second choice keep \(a\) as one
arbitrary variable. Use Heath-Brown's identity,
as in [W], Section 3:
\[
 \Lambda=\sum_{j=1}^{40}(-1)^{j-1}{40\choose j}
     \mu_0^{*j}*{\bf1}^{*(j-1)}*\log,\qquad
                    \mu_0=\mu_{\le N^{1/32}} .
\]
This is exact through \(4N\), since the
40-fold convolution power of
\(\delta_1-\mu_0*{\bf1}\) vanishes there.
Select one retained dyadic box by the triangle
inequality, keeping the interval tests on \(k\)
and \(ak\). The product of the length scales
of the atoms, including \(a\), is
\(X_0\asymp AP\ll N\). We can take all scales
at least one by changing a possible singleton
scale by a constant factor.

Each flat or logarithmic variable has scale
\(D\le N^{1/3}\). Indeed if \(D>N^{1/3}\),
fix the remaining variables of product \(h\).
The interval tests on the variable are still
intervals. By geometric summation and partial
summation, using divisor bounds on the other
variables, the whole box at \(x\) costs
\[
 \lesssim\sum_{h\ll N/D}\min(D,1/\|hx\|)
            \lesssim N/D+N/\lambda_N(x)\lesssim N^{2/3}.
\]
For the middle bound count the \(h\)'s with
\(\|hx\|\le b\) in the lattice of
\((h,N(hx-j))\), using volume in rank two,
and the shortest vector in rank one. The
result is
\(\ll (N/D)b+(N/D+Nb)/\lambda_N(x)\).
Sum over dyadic \(b\) down to \(1/D\).
The displayed estimate contradicts retention
since \(H>N^{2/3+\epsilon_0}\).

All atoms now have size at most \(C_0 N^{1/3}\)
for some fixed \(C_0\), taken large enough that
\(C_0^3N>X_0\). Merge groups as long as the
product of their scales is at most this threshold
\(C_0 N^{1/3}\). At most five groups remain:
otherwise three disjoint pairs would give
product greater than \(X_0\). The largest group
has scale \(M\ge X_0^{1/5}\). Separate all the
product tests by Perron as above. Collect the
chosen group and its complement; each grouped
coefficient costs at most a subpower by the
divisor bound. This gives (15) with
\(B=X_0/M\), also allowing an empty complement
of product one. From (16),
\[
       E\lesssim N^{7/3}+N X_0^{9/10}\sqrt Y
                   \lesssim N^{7/3}+N^{19/10}\sqrt Y .          \tag{24}
\]
Together with (23) and the level reductions,
this proves Proposition 3.

## 7. Progression coefficients and physical blocks

Let \(d\) be the positive step of \(\mathcal P\),
using \(d=1\) for a singleton, so \(dL\le2N\).
Put \(K_b(t)=b/(1+b\|t\|)\) for \(b\ge1\).
For any \(f,g\in L^2(\mathbb T)\) we have
\[
 \begin{split}
 \sum_{n\in\mathcal P}|\widehat{fg}(n)|^2
   &\ll\iint K_L(d(x-y))|f(x)g(y)|^2\,dx\,dy\\
   &\lesssim\sup_{1\le Y\le L}
         \sqrt{{\cal V}_{d,Y}(f){\cal V}_{d,Y}(g)} .
 \end{split}                                                       \tag{25}
\]
The coefficient is
\(\widehat f(n)=\int f(x)e(-nx)\,dx\).
Use the geometric sum over \(\mathcal P\),
then the arithmetic-geometric mean inequality
on \(|f(x)g(y)|,|f(y)g(x)|\) and symmetry.
Split the kernel into dyadic majorants
\(Y{\bf1}_{\|d(x-y)\|\le 2/Y}\) at scales
\(1\le Y\le L\). Only boundedly many neighboring
cells enter at each scale and Cauchy gives
the second line. Reflections \(g(x)\mapsto
g(-x)\) leave (10) unchanged.

For polynomials \(f\), one may replace the
left side by the sum over all aligned frequency
blocks \(J=[jD,(j+1)D)\) of
\(\sum_{n\in\mathcal P}|\widehat{f_Jg}(n)|^2\)
with the same final bound, at each fixed dyadic
integer length \(1\le D\le8N\). Here \(f_J\)
retains the frequencies in \(J\). Indeed the
first line now has \(\sum_J|f_J(x)|^2\) instead
of \(|f(x)|^2\). Use [W], (30), bounding this
by \(\lesssim K_N*|f|^2\), and
\[
                   K_N*K_L(d\,\cdot)\lesssim K_L(d\,\cdot).
\]
To see the last estimate, the pushforward of
\(K_N(x)\,dx\) by multiplication by \(d\) has
density at most \(K_{N/d}+O(\log(2N))\), by
summing the nearest and then the other terms
in the fiber. Here \(N/d\ge L/2\), and \(N/d\ge1\)
by the target range. For any argument \(t\),
one of \(\|z\|,\|t-z\|\) is at least
\(\|t\|/2\). If \(\|t\|\ge1/L\) bound the
corresponding kernel there by \(O(K_L(t))\)
and integrate the other. Otherwise use the
supremum of \(K_L\). This proves the estimate.

Apply this to [W], Sections 8–9. To be explicit,
take fixed \(u_a\) on a dyad and set
\[
 \begin{split}
 F_0(x)&=\sum_{ak\le4N}u_a\Lambda(k)e(akx),\\
 M_t(x)&=b_q\sum_{m\le4N}e(m(x-t)),\quad
 b_q=\sum_a \frac{u_a}a
              \frac{\mu(q/(q,a))}{\varphi(q/(q,a))},\\
 R_0&=F_0-\sum_t M_t .
 \end{split}
\]
Here \(t\) runs over reduced fractions modulo
one with \(q\le Z_0=\lfloor N^{1/3}\rfloor\);
\(m\) starts at one. Use primes on the symbols
for the other side and \(f^s(x)=f(sx)\).
Outside the arcs of radii \(Z_0/(qN)\) let
\(\mathfrak m\) denote the remaining set,
contained in \(\mathfrak d_N\).
By [W], (29), we have
\(\int|R_0-{\bf1}_{\mathfrak m}F_0|^4
\lesssim N^{7/3}\). By (10), (11) and dyadic
summation on \(k\), it follows that
\[
 {\cal V}_{d,Y}(R_0)
        \lesssim N^{7/3}
           +N^2\min\{\sqrt{L/A},N^{-1/10}\sqrt L\}
                       \qquad(1\le Y\le L).
\]
The other side has the corresponding bound
with \(B\) in place of \(A\). Thus (25) in
its block form gives both required squared
bounds on \((R_0)_J(R'_0)^s\).

For clarity the comparison [W], (31), already
gives
\[
 \sum_J\int\left|
 (F_0)_J(F'_0)^s-\sum_t(M_t)_J(M'_{s t})^s
                 -(R_0)_J(R'_0)^s\right|^2
                         \lesssim N^{7/3}.
\]
By Bessel its cost stays within our budget.
The model coefficient is the admissible
integer count in \(J\) times
\(\sum_{q\le Z_0} c_q(n)b_q b'_q\),
where \(c_q(n)\) is the Ramanujan sum.
Completion to all \(q\) costs \(\lesssim
N^{7/3}\) in total square and gives precisely
\(\sum_{a,b}u_av_b H_{a,b}(n)\)
as the factor of the count, by [W], (33)
and the Euler calculation there. In particular
the sign \(s\) does not conjugate coefficients.

The rest of [W], Section 9, applies without
change. Split the integer points of \(I\) into
at most two aligned blocks per length, using
Cauchy over lengths. For each \(n,J\) the
remaining boxes are disjoint. At any common
Fourier twist of the records the activity
intervals separate by rank comparisons with
logarithmic cost and bounded multipliers, so
we have the preceding bounds with fixed label
coefficients times bounded target factors.
The disjoint-box argument uses a **global**
dual normalization \(\sum_{n\in\mathcal P,J,B_0}
|z_{n,J,B_0}|^2=1\) and the same translated
overlap bound for the mixed first differences.
Restricting to the progression does not change
the argument. Finally rounding to lengths costs
\(\lesssim N^2\) and removing proper prime
powers costs \(\lesssim N^{7/3}\), already
over the whole range by [W], Section 9.
Sum over label dyads by the norm triangle
inequality for (6), and over the finitely many
types and signs. This proves Theorem 2.

## 8. The original mask and three gcds

Here we prove (4). The proof of the comparison
is already in [C] and [G]. We specify the
exact term where the new input goes, since the
step after projection is in general different
from the original step \(d\).

At fixed \(A,B\), [G], (2), bounds the squared
sum for \((r,h,j)\) not all equal by
\(\lesssim N^{7/3}\) even on all the targets.
In particular this handles \(r\nmid n\).
For \(r\mid n\) necessarily \(r=(h,j)\).
As in [G], Section 5, for the remaining
classes one can first remove the common-label
gcd test and then subtract \(r'\nmid n\)
with the same lists. Indeed use a further copy
of the lists for each \((r',h,j)\), emptying
the missing divisibility cases; this costs
[G], (19), and does not enlarge the coordinate
grid. It suffices to estimate the two-target-gcd
classes, with \([h,j]\ge X\).

Recall [C], (14), first line. For fixed waves
of [C], (5)–(6), use divisibility conditions
\(g\mid a,\ g'\mid b\) and let \(\ell=[g,g']\).
On \(\ell\mid n\), the coefficient at \(n\)
with both physical prefixes and \(J_n\) differs
from \(B_\ell(n)\) with total squared cost
\(\lesssim N^{7/3}/\ell\), even on all the
targets. This retains the physical prefixes
**inside the compared expression**. For
the short and free types [C], (6), on either
side, \(B_\ell=0\). For the two prime waves,
\[
                  B_\ell(n)=\widehat{E_\ell E'_\ell}(n)        \tag{26}
\]
with the residuals in [C], Lemma 2, both
formed from the original lists now restricted
to the multiples of \(\ell\). Here the prime
waves are von Mangoldt waves as in (8). The
parameters, selection rules and initial lists
are the same for all \(g,g'\) with this lcm.

In (26) we may assume \(\ell\ll N^{1/3}\),
or else one wave is empty. Set
\(N_\ell=\lceil N/\ell\rceil\).
In the notation of the proof of [C], Lemma 2,
we have \(E_\ell(x)=f(\ell x)\), where \(f\)
is bounded by the corresponding wave (8)
with parameters \(N_\ell,A/\ell\) in place
of \(N,A\) and coefficients \(u_{\ell a'}\)
on the rescaled labels \(a'\). A nonempty
wave has \(A/\ell\ge1/2\) and
\(A/\ell\ll N_\ell^{1/3}\). On the complement
of \(\mathfrak d_{N_\ell}\) in the **rescaled**
variable, \(|f|\lesssim N_\ell^{2/3}\).
Indeed for \(P<A/\ell\) use the trivial
bound; otherwise the rational envelope used
to select the residual dominates the principal
term at every denominator up to \(N_\ell\).
Use (9) at a minimizing denominator as in that
proof. This is the rescaled low-region estimate,
not an assumption about preimages of the
original major arcs. Also \(\int|f|^2\lesssim
N_\ell\). The same facts hold for \(f'\).

For \(\ell\mid n\), (26) is the coefficient
of \(ff'\) at \(n/\ell\). As \(n\) runs
through \(\mathcal P\) with this divisibility,
the new progression has length and step
\[
       L_\ell\le1+L(d,\ell)/\ell,\qquad
               d_\ell=d/(d,\ell)
\]
by a single congruence, using step one if a
singleton and omitting empty progressions.
It is contained in \([N_\ell,2N_\ell]\).
On the rescaled exterior use (11), first
choice, and on the complement use the preceding
pointwise bound times Parseval in the fourth
moment. By (25) on this progression,
\[
 \begin{split}
 \sum_{\substack{n\in\mathcal P\\\ell\mid n}}|B_\ell(n)|^2
    &\lesssim\sqrt{W_{A,\ell}W_{B,\ell}},\\
 W_{A,\ell}&=(N/\ell)^{7/3}
                 +(N/\ell)^2\sqrt{L_\ell\ell/A}.
 \end{split}                                                       \tag{27}
\]
All coefficient and divisor losses are absorbed
by the subpower convention; \(N_\ell\gg N^{2/3}\).

We detail how to use (27) rather than the
second line of [C], (14). Work separately for
each specified class \(h,j\). The exact gcd
tests use \(h\mid g\mid n,\ j\mid g'\mid n\)
with multipliers \(\mu(g/h)\mu(g'/j)\).
For common twist of the record vectors and all
the ranks used in comparisons, [C], Section 6,
first separates the tests on the full lists,
before these divisibility conditions. In
particular the bilateral weights are written
as in [S], (26), with the two short comparisons
\(a i^2\le U_n\lfloor n^{111/256}\rfloor\)
on the respective variables. The free terms
and short corrections are already of [C], (6)
after collecting, imposing the fixed upper
supports before rank separation. Only the
original von Mangoldt waves can produce (26).

Use [C], (20), for disjoint boxes with global
normalization over \(n\in\mathcal P,\ell\mid n\)
and the boxes at these targets. Inversion
and Cauchy thus give the same squared bounds
up to subpowers for the assembled errors
and main terms separately, just as in [C],
Section 6. The latter assembly is identical
for each \(g,g'\) of the same lcm even though
residual selection need not be linear. Thus
[C], (19), gives common coefficient
\[
  \sum_{\substack{h\mid g,\ j\mid g'\\ [g,g']=\ell}}
          \mu(g/h)\mu(g'/j)
              ={\bf1}_{h=j,\ h\mid\ell}\mu(\ell/h).
\]
The errors cost \(\lesssim N^{7/3}\) by Cauchy
at each target over divisor choices and
\(\sum_{g,g'\ll N^{1/3}}\tau(g)\tau(g')/[g,g']
\lesssim1\), by grouping by lcm. The common
terms have \(\ell\mid n,\ h=j\mid\ell\), so
again by Cauchy over divisor choices the cost
is at most
\[
 \lesssim\sum_{\ell\ge X}\sqrt{W_{A,\ell}W_{B,\ell}}
 \le\left(\sum_{\ell\ge X}W_{A,\ell}
           \sum_{\ell\ge X}W_{B,\ell}\right)^{1/2}
\]
where only the applicable indices are needed.
Finally
\[
 \sum_{\ell\ge X} W_{A,\ell}
  \lesssim N^{7/3}+\frac{N^2}{\sqrt A}
       \left(1+\sqrt L\sum_{\ell\ge X}
                           \frac{\sqrt{(d,\ell)}}{\ell^2}\right)
  \lesssim W_A(X).
\]
Indeed group by divisors \(b\mid d\), using
\(\sum_{\ell\ge X,\ b\mid\ell}\ell^{-2}
\ll1/(bX)\), and then \(\sum_{b\mid d}b^{-1/2}
\lesssim1\). The same holds on the other
side, proving (4) and Theorem 1.

## 9. Inputs and distinctions

* [D] External primitive Dirichlet critical-line
  theorem including conductor one, OpenAI
  family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1.
  We use this result through [S], [C], [G]
  and [W], not a new rebuild.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and
  T. Yang, *A mean-square estimate for the
  binary Goldbach problem under Dirichlet GRH*,
  Hexagon 2612.01454v1, Theorem 1.1 and
  Sections 2–3. The project at commit
  af617a84fae60f3c40e6e54e99ffe2a9232678f4
  adds Z. Wang as fourth author. The ordinary
  \(19/8\) result and the underlying bilinear
  lattice estimate are theirs. The convolution
  identity in Section 6 is due to D. R. Heath-Brown,
  Canadian Journal of Mathematics, 1982.
* [S] Note 64r1, Sections 2–3 and 6, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f.
  [C] Note 65, Sections 2, 4–7, SHA-256
  692ace5a107330c81b0bd01f29f0d8c0da30cfeca7f6e4de4fae1df073820897.
  [G] Note 66, Theorem 1 and Section 5, SHA-256
  2e624ec8f7d442bfc77013b2063e5cd583de6969ba33e1a657294934907118f5.
  These give the local estimates, the
  scale-sensitive B22 bound on the whole range,
  the projection with both moving cutoffs and
  the three-gcd transfer. For the upstream
  bilateral split see goldbach-proofs PR 9933.
* [A] Note 81, Theorem 1 and Sections 2–5, SHA-256
  26364faa2d08a217eba3bfff87c5f836427296eada66dff92c4bc991ba6ed466.
  [W] Note 82r1, Sections 1–3 and 8–9, SHA-256
  9e8c7bed0353478de16786f7f7e5d813fef4996bb9d2ed9e1b121497b07ecd3d.
  The former already gives a fixed saving on
  sparse target progressions for the ordinary
  discrepancy; the latter treats the physical
  weights on the whole range. Here Section 5
  counts integer collisions at a folded scale,
  including nonunits of the step. It does not
  need the prime-extraction graph argument.

For comparison, the earlier working Note 35
has estimates on arbitrary target sets \(E\),
of shape \(N^{7/3}+N^{7/4}|E|\) for two
deep weights and \(N^{7/3}+N^{9/5}|E|\)
for ordinary windows. These give \(7/3\)
up to sizes \(N^{7/12}\) and \(N^{8/15}\)
respectively. The longer ranges here require
the progression structure. By positivity
the estimates also hold for any subset of
such a progression, using its **containing**
length. No saving proportional to the density
is asserted. The nonrepresentation estimates
discussed in [Z], Section 1.2, do not concern
the same squared errors at represented targets.
This analytic paper argument does not lower
the whole-interval \(19/8\) exponent or give
the all-target signed bound required for B22.

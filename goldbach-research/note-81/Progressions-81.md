# A power saving on sparse progressions for the binary Goldbach mean square

**Research note 81.** 16 December 2026 UTC. AI-assisted paper draft.

On every arithmetic progression of at most
\(N^{1-\eta}\) targets in \((N,2N]\), the squared
ordinary Goldbach errors sum to
\(O_\eta(N^{19/8-\delta(\eta)})\), for every
fixed \(\eta>0\) and some \(\delta(\eta)>0\).
There is no further restriction on the step or
the first term. The comparison is with the
whole-interval bound of Zhou and collaborators
[Z], not that bound times the relative density
of the progression. We use the external primitive
Dirichlet critical-line theorem [D].

We also separate two positive semiprime models
for the ordinary error. Their distinguished primes
are near the fourth and fifth roots, respectively.
The mixed discrepancy has a fixed power saving
even on the whole interval. The two same-band
discrepancies are orthogonal up to a power saving
on sharp intervals, including under affine changes
of the target. Thus their squared sums add, up to
a smaller error, to the ordinary squared sum.
We do not lower the exponent for that whole sum.

## 1. Statements

Take \(N\) a sufficiently large integer, and let
\[
 \mathcal E(n)=\sum_{m=1}^{n-1}\Lambda(m)\Lambda(n-m)
                  -n\mathfrak S(n),\qquad
 \mathfrak S(v)=\prod_{p\mid v}\frac p{p-1}
            \prod_{p\nmid v}\left(1-\frac1{(p-1)^2}\right)
\]
where the products run over primes and \(\Lambda\)
is the von Mangoldt function including prime powers.
All results below use [D]. A saving means some
fixed positive saving in the exponent; it may be
decreased from line to line.

**Theorem 1.** For each \(0<\eta<1\) there is
\(\delta=\delta(\eta)>0\) such that every finite
arithmetic progression \(\mathcal P\subset(N,2N]\)
of length at most \(N^{1-\eta}\) satisfies
\[
        \sum_{n\in\mathcal P}|\mathcal E(n)|^2
                       \ll_\eta N^{19/8-\delta}.                  \tag{1}
\]
In particular this holds for consecutive short
intervals, and for a full residue class in the
dyadic interval when its cardinality meets the
hypothesis. This is a bound on the mass on **one**
progression. It does not assert a saving over the
mean per integer from [Z]. It is not a bound on
arbitrary sets of the stated size.

For the finer statements fix any
\(0<\kappa\le1/100\). Separate the two bands of
Note 80 [P]. Use labels
\[
 \mathcal A_0=\{1\},\qquad
 \mathcal A_r=\{a\ {\rm prime}: N^{1/r-\kappa}\le a
                         \le N^{1/r+\kappa}\}\quad(r=4,5),
\]
with weights \(c_1=1,\ c_a=(r-1)/r\) in band \(r\),
and \(w_a(x)=\log x/\log(x/a)\) for \(x\ge2a\),
zero below. For \(g=(a,b)\) put
\(J_{a,b}(n)=g\mathfrak S(abn/g^3)/(ab)\) if
\((a,n)=(b,n)=g\), and zero otherwise.
For \(i,j\) in \(\{0,4,5\}\) put
\[
 \begin{split}
 D_{ij}(n)=\sum_{a\in\mathcal A_i,\ b\in\mathcal A_j}
  c_a c_b\Bigg(&\sum_{\substack{ap+b\ell=n\\p,\ell\ {\rm prime}}}
                     \log(ap)\log(b\ell)\\
              &-J_{a,b}(n)\int_0^n w_a(x)w_b(n-x)\,dx\Bigg).
 \end{split}                                                       \tag{2}
\]
Use ordered counts including coincidences.
Write \(A=D_{44},\ B=D_{55}\).

**Theorem 2.** There is \(\delta=\delta(\kappa)>0\)
such that
\[
 \sum_{N<n\le2N}
  \left(|D_{45}|^2+|\mathcal E-A-B|^2+
         |D_{04}+A|^2+|D_{05}+B|^2\right)(n)
                   \ll_\kappa N^{19/8-\delta}.                    \tag{3}
\]
Uniformly for nonzero integer slopes \(d,e\)
and any integer offsets \(b,c\), if \(I\)
is any interval of integers with \(dm+b,em+c\)
both in \((N,2N]\) throughout, then
\[
     \left|\sum_{m\in I} A(dm+b)B(em+c)\right|
                   \ll_\kappa N^{19/8-\delta}.                    \tag{4}
\]
In particular on every arithmetic progression
\(\mathcal P\subset(N,2N]\), including the whole
interval, we have
\[
    \sum_{n\in\mathcal P}|\mathcal E(n)|^2
    =\sum_{n\in\mathcal P}\left(|A(n)|^2+|B(n)|^2\right)
                          +O_\kappa(N^{19/8-\delta}).              \tag{5}
\]
The same conclusions hold with \(D_{00}\) for
\(\mathcal E\). With \(\delta\) depending also on
\(\eta\), (1) holds for all the individual
\(D_{ij}\). In (5) one may take only the even
targets of any such progression. On the whole
range, a power saving for \(\mathcal E\) is now
equivalent to power savings for **both** \(A,B\);
there can be no cancellation hiding the mass of
either at this precision. Here and throughout
the bands use the common scale \(N\), not a
target-dependent scale.

## 2. Frequency reduction

Write \(Q=\sqrt N,\ e(x)=\exp(2\pi i x)\), and use
the circle of mass one. For the moment \(e\) in
the phase denotes the exponential, not a slope.
All exponents of lengths and counts in the proof
are to base \(Q\), unless the base is displayed.
Write \(f\lesssim g\) for
\(f\ll_\epsilon Q^\epsilon g\) for every positive
\(\epsilon\). On a sequence, this allows a factor
\(Q^{o(1)}\). We take subsequences for the limits of
bounded exponents, and speak of a quantity of
exponent \(a\) if it is \(Q^{a+o(1)}\).
Cutoffs in estimates with this convention may
be enlarged by prescribed subpower factors where
indicated. A strict inequality of limiting
exponents absorbs all such losses.

Let
\[
 F_i(x)=\sum_{a\in\mathcal A_i} c_a
             \sum_{ap\le2N,\ p\ {\rm prime}}\log(ap)e(apx).
\]
Use \(\mathfrak m\) outside the arcs of radii
\(N^{1/3}/(qN)\) at all reduced fractions of
denominator \(q\le N^{1/3}\). For
\(\lambda_Y(x)=\min_{j\ge1}(j+Y\|jx\|)\), with
distance to the nearest integer, we have
\(\lambda_N(x)\ge N^{1/3}/10\) on this set.
Use Fourier coefficients with negative sign.
From [P], Sections 2, 8 and 9, for some \(\epsilon_0>0\)
depending on \(\kappa\),
\[
 \begin{split}
 &\int_{\mathfrak m}|F_i|^4\lesssim Q^{19/4},\qquad
   \int_{\mathfrak m}|F_0+F_4+F_5|^4
                       \ll_\kappa Q^{19/4-\epsilon_0},\\
 &\sum_{N<n\le2N}
    |D_{ij}(n)-\widehat{{\bf1}_{\mathfrak m}F_iF_j}(n)|^2
                       \ll_\kappa Q^{19/4-\epsilon_0}.             \tag{6}
 \end{split}
\]
The first estimate is the individual bound in
[P], (4), with proper powers removed; the
major-arc proof there uses only upper bounds on
the short labels and applies to each pair of
bands separately. Also \(D_{00}-\mathcal E\)
is \(\lesssim\sqrt N\) per target by [P], Section 9.
In particular all individual squared sums on the
whole interval are \(\lesssim Q^{19/4}\), by
Bessel. Factoring out \(F_0+F_4+F_5\) and using
Cauchy gives (3) once we bound
\[
                   \int_{\mathfrak m}|F_4 F_5|^2                 \tag{7}
\]
by a power less than \(19/4\). For example
\(F_0F_4+F_4^2=F_4(F_0+F_4+F_5)-F_4F_5\).

For \(r,s\) in \(\{4,5\}\) consider also
\[
 \iint_{\mathfrak m^2}|F_r(x)|^2 |F_s(y)|^2
   \min(L,1/\|d x-e y\|)\,dx\,dy ,                               \tag{8}
\]
with value \(L\) for the minimum at an integer.
Use integer \(2\le L\le 2N\) and nonzero integer
slopes with
\(\max(|d|,|e|)\le 2N/L\).
We will prove strict savings over \(Q^{19/4}\)
for (7) and the following two cases of (8):

* \(L\le N^{1-\eta}\), any \(r,s\);
* \(r=4,s=5\), all \(L\).

Indeed (8) bounds the corresponding sum of products
of Fourier coefficients of
\({\bf1}_{\mathfrak m}F_r^2,{\bf1}_{\mathfrak m}F_s^2\)
at affine targets, conjugating the second, by
the geometric sum on \(I\) of length \(L\).
The integer offsets only give phases.
The slope bounds follow from the target range.
The second line of (6) transfers this to (2) with
a power saving by Cauchy since each target is used
once per map. A singleton costs \(\lesssim N^2\)
directly by the divisor bound. This proves (4)
and gives (1) for \(A,B\). Expanding the squares
in (3), again using Cauchy for its errors, then
gives (5), (1) and the other assertions. For (1)
alone fix \(\kappa=1/100\).

## 3. Critical levels and prime labels

Here are the needed consequences of [P] and [Z].
Suppose a \(1/N\)-separated set \(\Theta\) of
\(R\) points on \(\mathfrak m\) has
\(H\le |F_r|<2H\), \(r=4\) or 5, and
\[
                      RH^4/N\gtrsim Q^{19/4}.                     \tag{9}
\]
Then there is equality of limiting exponents
in (9). Write \(H=Q^{3/2-v+o(1)}\),
\(R=Q^{\rho+o(1)}\). Put \(a=2/r\).
We have
\[
 \begin{split}
 &0\le v\le1/8,\quad u=1/4-2v,\quad
       \nu=1+2v,\quad \rho=\nu-u,\qquad g=1-2v,\\
 &r=5\ \Longrightarrow\
       v=1/10,\quad u=1/20,\quad \rho=1.15,\quad g=.8,\\
 &\lambda_N(x)\gtrsim Q^g,\quad
   \#\{x\in\Theta:\|jx\|\lesssim W/N\}\lesssim W Q^{-g}
        \quad(1\le j\lesssim W,\ 1\lesssim W\lesssim N).
 \end{split}                                                       \tag{10}
\]
The last two estimates are on the original scale,
uniformly in the permitted tests. Here we may
discard a set of smaller exponent of observations
before imposing these two estimates.

To verify this use of [P], all the proofs of
its fourth-moment bounds from the selection of
observations onward start with the inequality (9)
and separation, not with a lower bound on the
measure of the level. One can select a Farey
denominator dyad by pigeonholing, retaining the
exponent. Proper powers on the short or long
coordinate cannot carry (9), by the same proof
in [P], Section 8, which likewise uses only
separated observations. For example in the long
coordinate the supremum and squared coefficient
sum are \(\lesssim Q^{1.26}\); use the large sieve
for the second power and the supremum for the
remaining two. These assertions apply also after
restricting the short label to a dyad. Thus
one may restore powers when applying the
classification of [P], Sections 3–6, losing
only a negligible part at the selected height.
That classification for a single wave leaves
only four atoms of exponent \(1/2\) or five of
exponent \(2/5\), no other positive exponents,
and no fixed excess over (9). The short label
is a product of a subset of those atoms. Its
allowed band forces exactly one atom, of size
\(a\); for a label in the fifth-root band the
five-atom case of [P], Section 5, requires
\(2v-1/5=0\). This reasoning holds on any
retained short-label dyad that alone reaches
the height up to subpower factors. Indeed the
argument for single waves does not perform the
central cancellation; adding an interval test
on the label makes no change in it.
The last line of (10) is [P], (5), using the
same local estimates; for genuine primes one
can subtract the proper-power terms, or discard
the negligible set just described and use (5)
for the wave with powers. In the latter convention
take (10) on the remaining set only.

We record the incidence output with the details
needed for using it twice. In any subfamily of
the same exponent, one may retain that exponent
of observations and a dyad of short label primes
\(p\sim M\), \(M=Q^{a+o(1)}\), so each retained
observation \(x\) uses
\(Q^{a-\sigma+o(1)}\) distinct primes in the
dyad for some \(0\le\sigma<a\), with
\(\sigma\le u\) when \(v=1/10\). Their dilates
\(px\) occupy at most \(Q^{\nu-2\sigma+o(1)}\)
cells in the partition into \(\lceil N/M\rceil\)
equal half-open intervals. Each retained
observation has
\[
                           \lambda_N(x)\gtrsim Q^{1-u}.           \tag{11}
\]
When starting with two matched sets of the
same exponent, with a bijection, one can do
this on the first and then on its retained
partners in the second. The first data restrict
to this smaller set. All chosen observation
degrees are uniform up to subpower factors.

Here is a verification. Select a Farey dyad
\(q\asymp Q^{r_0+o(1)}\) of order \(\lfloor Q\rfloor\),
and a label dyad reaching the height up to
subpowers at each of the retained points,
using logarithmically many choices. As in [P],
Section 2, \(1-u\le r_0\le1\) and (11) holds.
By the preceding classification \(M\) has the
asserted exponent. Write \(B_0=N/M\).
The absolute contribution of that label is
bounded up to logarithms by
\[
 C(px)=\max_{z\le 2B_0}
    \left|\sum_{\ell\le z,\ \ell\ {\rm prime}}e(\ell px)\right|,
\]
by partial summation. The sampling estimates
of [Z], (4.3)–(4.4), apply to this maximum.
In detail, for each dyadic interval in the
usual binary decomposition of prefixes of
\([1,\lceil2B_0\rceil]\), let \(C_I\) denote
the corresponding prime sum. To majorize
the sum of squared maxima at \(1/B_0\)-separated
samples within \(O(W_0/B_0)\) of \(z\), use
\[
 J(z)=C_1(\log Q)^2 B_0\!
       \sum_I\int_{|t|\le C_1 W_0/B_0}
       ( |C_I(z+t)|^2+|C_I'(z+t)/B_0|^2 )\,dt
\]
with a sufficiently large constant and
\(W_0=Q^{1-r_0+o(1)}\ge1\) the Farey width
factor (take the ratio of \(Q\) to the lower
dyadic denominator endpoint). This follows
from local Sobolev, binary decomposition and
bounded overlap. The coefficients across all
intervals have total squared norm
\(\lesssim B_0\), also for the normalized
derivatives, so over distinct reduced
fractions of denominator \(\le T\) the sum of
\(J\) is \(\lesssim W_0(B_0+T^2)B_0\)
by the additive large sieve. Also over all
occupied cells at a given level of \(C\),
the sum of squared representative values is
\(\lesssim B_0^2\), by the same prefix argument
and separating into colors.

For use below we need \(\sigma\le u\) for the
fifth-root labels. In the fourth-root case we
need it only at \(v=1/10\); otherwise the weaker
\(0\le\sigma< a\) suffices. We give the
improved assertion in precisely these two
situations. Here \(u=.05,\ r_0\ge.95\).
Write the approximant as \(c/q\). Delete
\(p\mid q\), and delete pairs above a repeated
image \(pc\bmod q\) from distinct \((c,p)\),
as in [Z], Section 4.2. For distinct unit
numerators \(c,c'\), the number of pairs of
primes with \(pc\equiv p'c'\bmod q\) is now
\(\lesssim 1+M^2/q\), at most \(Q^{.05+o(1)}\).
Indeed fix one pair; determinants with it
are divisible by \(q\), and each determinant
allows \(O(1)\) choices by coprimality and
comparable sizes. Thus the estimate for the
squared contribution of repeated images
in [Z] costs the extra factor \(Q^{.05+o(1)}\)
at most. Explicitly there are \(\lesssim Q^{2v}\)
observations per denominator. If \(d_{q,j}\)
counts distinct pairs at an image, then
\(\sum_{d_{q,j}\ge2}d_{q,j}^2
  \lesssim Q^{r_0+4v+.05}\).
The \(O(W_0)\) displacements per \((c,p)\)
have separated dilates at scale \(1/B_0\).
By Cauchy, using \(J\), the squared loss is
\(\lesssim W_0 Q^{r_0+4v+.05}W_0 Q^{2r_0}B_0\).
For \(p\mid q\) there are \(O(R)\) samples
and at most \(\lesssim M Q^{2v}\) per reduced
fraction of denominator \(\ll Q^{r_0+o(1)}/M\);
the squared loss is
\(\lesssim R M Q^{2v} W_0 B_0^2\).
Both are smaller than \((RH)^2\) by fixed powers
for \(a=.4,.5\). Here \(2(r_0-a)<2-a<2r_0\).
Consequently outside a negligible set of
observations the remaining absolute sum still
reaches \(H\) up to subpowers. The squared
sample sum is \(\lesssim W_0 Q^{2r_0} B_0\)
since each image now has one pair.

At each observation select one dyadic level
of size \(F=Q^{3/2-v-a+\sigma+o(1)}\) of \(C\)
carrying the required sum; discard values below
one and pigeonhole for a common level.
Thin its incidences at each point to exponent
\(a-\sigma\). Necessarily \(\sigma\ge0\);
the squared sample bound just proved gives
\(\sigma\le u-1+r_0\le u\) in the two stated
situations. In the other fourth-root cases skip both
deletions and the improved bound. Here
\(\lambda_{B_0}(px)\gtrsim Q^{g-a}\)
by \(\lambda_N(x)\ll M\lambda_{B_0}(px)\).
The ordinary prefix estimate from [P], Section 8,
by partial summation and removal of powers, gives
\(C(px)\lesssim B_0 Q^{a-g}+B_0^{3/4}
 \lesssim Q^{5/4}\).
Thus \(\sigma\le3/8<a\).
The occupied-cell bound follows from
\(B_0^2/F^2\). This proves the incidence output
with the stated qualification.

## 4. Two configurations forced by a failure

Suppose an asserted strict saving for (7) or (8)
fails for fixed parameters. We may take a sequence
reaching exponent at least \(19/4\), since the
bounds being tested are uniform. In (8) majorize
the kernel by a sum of \(O(\log N)\) terms
\[
        (N/T){\bf1}_{\|d x-e y\|\le T/N},
                \qquad N/L\le T\le 2N
\]
up to constants, taking geometric steps from
\(N/L\). Thus \(|d|,|e|\le2T\).
Select one such scale and dyadic heights
\(H_1,H_2\). Values below one in either factor
are negligible by the integrated kernel bound
\(O(\log(2N))\) and Parseval. Take maximal
\(1/N\)-separated sets on each selected level,
of cardinalities \(R_1,R_2\). Write \(J\) for
the number of pairs of representatives with
\(\|d x-e y\|\ll T/N\), using a constant wide
enough after moving to representatives.
Covering by their neighborhoods gives
\[
   Q^{19/4}\lesssim
     \frac{J H_1^2 H_2^2}{N T},\qquad
     J\ll T\min(R_1,R_2).                                        \tag{12}
\]
For the second bound, on fixing one point,
the other lies in at most \(O(|e|)\) intervals
of length \(O(T/(N|e|))\), or use \(d\) with
the roles interchanged. For (7) the identical
argument uses \(T=1,\ d=e=1\).

It follows that both levels reach (9) with
equality of exponents: the right side of
(12) is bounded by a constant times the
geometric mean of their two quantities in (9),
each of which is \(\lesssim Q^{19/4}\) by
Section 3. Also both sets have the same
exponent \(\rho\), hence the same \(v\),
and \(J\gtrsim T Q^\rho\).
One may discard sets of smaller exponent
on either side at this stage. Write \(T=Q^{t+o(1)}\),
so \(0\le t\le\rho\le1.25\).

**Configuration I: \(t>0\).** One side alone,
say \(r\), now has dense clusters. Partition
the circle of \(d x\) into
\(\lceil N/T\rceil\) cells (at least one).
All but a negligible fraction of the required
pairs can be retained using only cells with
\(Q^{t+o(1)}\) points of that side. Indeed a cell
contains \(O(T)\) points by separation in \(x\);
each \(e y\) uses \(O(1)\) cells and discarding
cells of occupancy below \(T Q^{-\epsilon}\)
loses a power for each fixed \(\epsilon>0\).
Take \(\epsilon\) tending slowly to zero.
This leaves an exponent \(\rho\) of points.
In particular, for (8) with short \(L\) this
case always applies since \(t\ge2\eta\).

**Configuration II: \(t=0\).** We only need
\(r=4,s=5\) here. The pairs in (12) contain
a matching of exponent \(\rho\), by greedy
selection since each degree is \(\lesssim1\).
By (10) both sides have \(v=.1,\ u=.05\)
and \(\rho=1.15\). Use the fifth-root
observations as the common set and the
incidence outputs of Section 3 on both sides,
after restriction to matched subfamilies.
We can put the fourth-root labels on the
fifth-root observations, retaining the same
occupied-cell upper bound up to subpowers.
Indeed if \(p\) is such a label, then
\(\|d p x-e p y\|\ll M T/N\). For one
cell of \(p x\), the points \(p y\) can lie in
at most \(O(|d|+|e|+T)\) cells of the same
size, a subpower cost. Use the actual cells of
\(p y\), not approximate equalities on the
old grid. This observation also handles negative
slopes. The two prime families in this case
are disjoint by a fixed power.

## 5. Counting after dilation and coarsening

We give the details of Configuration I. Apply
Section 3 to the fine points in the dense cells,
retaining their original dense cells for
nonconcentration tests even if some fine points
are later discarded. Put
\[
   Y=N/T,\qquad B_0=N/M,\qquad B_c=Y/M .
\]
Use the centers \(X\) of the dense cells of
\(d x\), at resolution \(1/Y\), as coarse
observations. They are separated at that
scale up to constants; their number has
exponent \(\rho-t\). From (10), (11) we have
\[
 \begin{split}
   &\lambda_Y(X)\gtrsim Q^{1-u-t},\\
   &\#\{X:\|q X\|\lesssim W/Y\}
           \lesssim W Q^{-g}\quad(1\le q\lesssim W\lesssim Y).
 \end{split}                                                       \tag{13}
\]
For the first line take any retained point
from the cell and use
\(\lambda_N(x)\ll T\lambda_Y(X)\).
For the second, **all** original fine points in
that cell satisfy \(\|qd x\|\lesssim WT/N\);
use (10) at \(|qd|\) with budget \(O(WT)\)
up to subpowers, and divide by the lower
occupancy \(Q^{t-o(1)}\). In the first line we
only need centers with a retained point; in
the second line the original fine points used for
density are taken after imposing (10).
These estimates include the indicated
subpower enlargements.

Delete labels dividing \(d\), costing \(O(1)\)
per fine point and thus negligible by
\(\sigma<a\). A fine incidence \((x,p)\)
supplies a coarse incidence \((X,p)\).
Put \(y_p(X)\) equal to the center of the cell
of \(p X\) at resolution \(1/B_c\), always using
the ceiling of the bandwidth for the cell count.
It is within \(O(1/B_c)\) of \(d y\), where \(y\)
is the occupied fine center of \(p x\).
A coarse center thus uses at most \(O(T)\)
distinct fine centers \(y\), by spacing and
\(|d|\le2T\); a given fine center is used at
only \(O(1)\) coarse centers.

Select a dyadic range for the number of fine
centers used at a coarse center, then a dyadic
range for the number of fine incidences in a
coarse incidence, each time retaining the full
exponent of fine incidences. Denote the two
exponents by \(h,k\). We have
\[
                   0\le k\le h\le t.                             \tag{14}
\]
Indeed at fixed \(X,p,y\) the number of fine
points is bounded. For their difference \(z\),
\(\|d z\|\ll T/N,\ \|p z\|\ll M/N\).
The nearest integers cross-multiply exactly
because \(MT/N=o(1)\) by \(t\le1.25,\ a\le.5\).
Coprimality gives \(\|z\|\ll1/N\), as required.
Consequently the number of retained **distinct**
coarse incidences has exponent \(i\), and the
number of occupied coarse centers is bounded by
\[
    i=\rho+a-\sigma-k,\qquad
          \#\{y_p(X)\}\lesssim Q^{\nu-2\sigma-h}.                 \tag{15}
\]
The upper bound uses the original fine count,
not a lower estimate for occupancy after the
second selection.

For reference, writing \(n_{y,p}\) for the number
of coarse incidences at a center and prime, we have
\[
                \sum_{y,p} n_{y,p}^2\lesssim M Q^{\rho-t}.        \tag{16}
\]
This is the Fejér argument of [Z], Section 4.3:
majorize \(\|p(X-X')\|\ll1/B_c\) by a constant times
\(J^{-2}|\sum_{j=1}^J e(jp(X-X'))|^2\),
\(J\) a sufficiently small constant times
\(B_c\), rounded down. The zero frequency costs
\(O(M(\#X)^2/B_c)\); here \(\#X\lesssim B_c\)
since \(\rho<2-a\).
The nonzero frequencies \(jp\ll Y\) have
subpower multiplicity; the dual additive large
sieve on the centers gives \(\lesssim Y(\#X)/B_c\).
In Configuration II the same estimates apply to
each family separately, using the fifth-root
observations themselves as \(X\), with
\(Y=N,\ t=h=k=0\) and with (13) on this set.
In (15) the two families can have different
\(\sigma\)'s, and each point then has the
degrees from Section 3.

## 6. Excluding a dense fourth-root level

Take Configuration I with \(a=.5\).
Pair the coarse incidences on their center
\(y_p(X)\). By (15) and Cauchy the number of pairs
is at least, up to subpowers,
\[
 Q^{2i-\nu+2\sigma+h}
   = Q^{\rho-t+.75+2v+t-2k+h}
   \ge Q^{\rho-t+.75+2v}.                                         \tag{17}
\]
Pairs with the same prime are negligible by
(16). For the rest we sharpen the line and
plane estimates of [Z], Lemma 3.2, by retaining
the primality of the two labels. This is useful
when \(t\) is large and the first line of (13)
may be weak.

At fixed \(X,X'\) the collisions have distinct
primes \(p,p'\sim M\) and
\(\|pX-p'X'\|\ll1/B_c\). Consider all lattice
points
\((s,s',sX-s'X'-j)\), \(s,s',j\) integers,
in a centered box of radii fixed large multiples
of \(M,M,1/B_c\). Group the contributing pairs
of observations by rank and dyadic count \(K\)
of these points. We use
\[
                  K\gg\max(1,M^2/B_c).
\]
For the volume lower bound place a translate of
the half-sized box with at least its volume in
points of the determinant-one lattice (average
over the torus of that lattice); subtract one
of the points. In rank three there is also the
matching upper bound \(O(M^2/B_c)\), by the
full-rank volume estimate [Z], Lemma 3.1.
This gives at most
\(Q^{2(\rho-t)+t-.5+o(1)}\) collisions,
saving a fixed power in (17) since
\(\rho=.75+4v\).

In rank one \(K\ll1\): the prime pair is
coprime with coordinates comparable to \(M\).
Use the dual vector perpendicular to the line,
as in [Z], Lemma 3.2. In rank two use the
primitive normal to the plane. In either case
there are integers \(z>0,h_1,h_2\) with
\[
 \begin{split}
   &(z,h_1,h_2)=1,\quad z\ll Z,\qquad
    |zX-h_1|,\ |zX'-h_2|\ll Z/Y,\\
   &p h_1-p'h_2=zj,\qquad
     Z=\begin{cases}
          M\sqrt{B_c} &\text{in rank one},\\
          M^2/K       &\text{in rank two}.
        \end{cases}
 \end{split}                                                       \tag{18}
\]
Here \(j\) belongs to the actual collision.
For clarity, in rank one scale the box by
\({\rm diag}(1/M,1/M,B_c)\).
The perpendicular dual lattice has area
\(O(M^2/B_c)\), by extending the primitive
generator of bounded length to a lattice basis
and taking the cross product of the last two
dual basis vectors. The short dual vector has
length \(O(M/\sqrt{B_c})\) and coordinates
\((M(h_1-zX),M(zX'-h_2),z/B_c)\).
In rank two the three bounds for the normal are
the projected area bounds \(M^2/K,M/(B_c K),M/(B_c K)\)
on the plane lattice, as in [Z]. Each nonzero
projected area is its covolume, and the projection
is then injective. The two error bounds in (18)
tend to zero by a power: in rank one this uses
\(B_c\gtrsim Q^{.25}\), and in rank two
\(M/(B_c K)\ll 1/M\). Thus \(z\ne0\),
and we can change sign and reduce.

In both ranks \(Z^2/Y\lesssim M\):
for rank one this is equality, and in rank two
it follows from \(K\gg\max(1,M^2/B_c)\).
Also \(Z\lesssim Y\). At fixed \(X\), (18)
and primitivity imply \((z,h_1)\mid p'\).
Thus the common factor is either one or a
single prime of size \(M\). The reduced vectors
\((z,Y(zX-h_1))\) of size \(O(W)\) number
\(O(1+W^2/Y)\), by volume or uniqueness of
a primitive vector on a line with positive
first coordinate. Applying this at \(Z\) and
at \(O(Z/M)\) shows that there are
\[
        \ll 1+Z^2/Y+ M(1+Z^2/(M^2Y))\lesssim M
\]
possible denominators in (18) for this \(X\).
Each \(z\) allows \(\lesssim Z Q^{-g}\)
partners by (13). Counting at most \(O(K)\)
collisions per pair, the upper bound per
initial observation is \(\lesssim M K Z Q^{-g}\).
Its exponent is at most
\(.75+2v-t/2\) in rank one and \(.5+2v\)
in rank two. Both are strictly below the
requirement of (17). The logarithmic number of
classes is harmless. This excludes the case.

## 7. One graph with two choices of labels

The remaining cases have
\(\rho=1.15,\ \nu=1.2,\ u=.05,\ g=.8\).
We use two roles for labels. The fixed labels
are primes \(p,p'\sim P\) of exponent \(b\).
The moving labels are primes \(s,s'\sim M\)
of exponent \(a=.4\). The two instances are
\[
 \begin{array}{c|c|c|c}
 &b&t&\text{incidences}\\ \hline
 {\rm I}\ (r=5)& .4&0<t\le1.15&\text{same family for both roles}\\
 {\rm II}& .5&0&\text{fourth-root fixed, fifth-root moving}.
 \end{array}
\]
We use the label-exchange graph of [Z], Section 5.
Put \(Y=N/T\) in I, \(Y=N\) in II.
The cells have resolutions \(P/Y,M/Y\),
respectively, with ceilings as before.
We retain \(h,k,\sigma\) from (14)–(15) for
the fixed labels, zero \(h,k\) in II.
Write \(\tau\le .05\) for the moving-label
parameter of II.

By (16) one can keep the exponent
\(i=\rho+b-\sigma-k\) of fixed incidences with
\[
             n_{y,p}\lesssim Q^{\sigma+k-t}\lesssim Q^{.05}.
\]
Indeed remove multiplicities above a large
constant times the second moment divided by
the count. Apply the same rule with exponent
\(\tau\) for the moving labels of II.
In II we can first retain the exponent of
observations with both degrees of the indicated
exponents: use the uniform degrees before
truncation and choose the truncation constants
(or subpower factors) to delete a negligible
fraction for each family, then remove points
losing over half of either degree. Keep these
moving incidences fixed. In I use the same
retained set for both roles at every selection.

As in [Z], Section 5.1, select a dyad of counts
per fixed label and then one per fixed center,
keeping exponent \(i\). Denote the exponents for
the number of selected fixed labels and centers
by \(b-\pi,n\), writing
\[
    n=1.2-2\sigma-h-f,\qquad f\ge0,\quad \pi\ge0.
\]
The degree upper bounds at a fixed label and a
fixed center have exponents \(i-b+\pi,i-n\).
Here the count of labels is from the first
selection, so the first bound persists.
Write \(v_{pp'}\) for the number of ordered
observation pairs with the two distinct fixed
labels reaching one fixed center, using zero
on the diagonal. Then
\[
 \sum_{p,p'}v_{pp'}\lesssim Q^{m_0+2b},\qquad
 \sum_{p'}v_{pp'}\lesssim Q^{m_0+b+\pi},\qquad
 m_0=2i-n-2b=1.1-2k+h+f .                                         \tag{19}
\]

Count walks \((s,X,p)\) using both families
and distinct labels. The following table gives
lower exponents \(l_1\) for the walks and
\(l_2\) for pairs of walks sharing \(s\) and
the fixed center, with different \(p,p'\):
\[
 \begin{array}{c|c|c}
      & l_1 & l_2 \\ \hline
  {\rm I} & 2i-\rho+t & 2.3-2\sigma-4k+2t+h+f+\pi\\
  {\rm II}& i+.4-\tau & 2.5-2\tau+f .
 \end{array}                                                       \tag{20}
\]
Indeed in I use Cauchy on the observations;
the diagonal is negligible since
\(i-(\rho-t)=.4-\sigma+t-k\ge.35\).
In II use the retained moving degree.
For the second column of counts use Cauchy
again with at most \(Q^{a-\pi+n+o(1)}\) classes
in I, \(Q^{a+n+o(1)}\) in II. Equal fixed
labels cost at most \(Q^{.05+o(1)}\) per walk
and the gain \(l_2-l_1\) exceeds \(.05\)
by a fixed amount.

Select one dyadic range for \(v_{pp'}\)
among these records. If its exponent is \(m'\),
put
\[
 \xi=(m'-m_0-2\pi)_+,\qquad m=m_0+2\pi+\xi .
\]
On the symmetric list of fixed label pairs
in the dyad we have \(v_{pp'}\lesssim Q^m\)
and degree at most \(Q^{b-\pi-\xi+o(1)}\)
by (19). Write the record, apart from the
common moving label, as
\(E=(y_s(X),y_s(X'),p,p')=(y,y',p,p')\).
At prescribed \(s,E\) there are
\(\lesssim Q^{.05}\) records: first use the
multiplicity at \(y,s\); the other observation is
then prescribed at \(p',s\). Indeed knowing two
cells at distinct primes determines \(O(1)\)
observations by cross-multiplication and spacing,
since \(PM/Y=o(1)\) by \(t\le1.15\).
For each possible record
\(\|p y-p'y'\|\ll PM/Y\).

Let \(n'\) be an upper exponent on the number
of moving centers: use \(n\) in I and
\(1.2-2\tau\) in II. As in [Z], (5.4), apply
the normalized Fejér kernel with length a
small constant times \(Y/(PM)\) to this last
inequality. Its zero frequency is bounded by
the number of label pairs times the squared
center count, divided by that length.
At the other frequencies use
\(2|uv|\le |u|^2+|v|^2\) across the allowed
pairs, then the maximum degree and the dual
large sieve on moving centers. The frequencies
\(jp\ll Y/M\) have subpower multiplicity.
It follows that the number of \(E\)'s has
upper exponent
\[
          n'+2b-\pi-\xi+
             (n'-(2-t-b-a)-\pi)_+ .
\]
In I use the upper bound
\(e_*=n+.8-\pi-\xi+\lambda\) with
\(0\le\lambda=(t-2\sigma-h-f-\pi)_+\le t-h\).
In II use \(e_*=2.3-4\tau-\pi-\xi\), valid
since \(\tau\le.05\).

Pairing at each \(E\) gives at least exponent
\(2l_2-e_*\) of ordered pairs of records with
different moving labels. Coincident moving labels
are negligible since \(l_2-e_*\ge.2\),
using (14), and prescribed \(s,E\) had exponent
at most \(.05\). At fixed \(p,p'\) make the
\(v_{pp'}\) pairs of observations the vertices.
Each pair of records just counted gives an edge
with labels \(s,s'\), between two such vertices:
in both coordinates the moving label on the
first vertex and the second moving label on
the second vertex give the same moving center.
These data recover the records, and reversal
swaps the labels. All four labels are distinct.

Dividing by the total vertex bound in (19) and
pruning below a quarter of the average degree
gives a nonempty graph with at most \(Q^{m+o(1)}\)
vertices and minimum outdegree
\(\gtrsim Q^{2a-H}\), where
\[
 \begin{array}{c|c|c}
 & H & z_*=m+2H\\ \hline
 {\rm I} & .1+2\sigma+6k-4t-2h-2f-3\pi-\xi+\lambda
   &1.3+4\sigma+10k-8t-3h-3f-4\pi-\xi+2\lambda\\
 {\rm II}& .2-f-\pi-\xi & 1.5-f-\xi .
 \end{array}                                                       \tag{21}
\]
In particular \(H\le.2,\ z_*\le1.5-t\),
by \(k\le h\le t\), \(\lambda\le t-h\) in I.
Prescribing either edge label at a given vertex
leaves \(\lesssim Q^{a+.05}\) edges: choose the
other label, use moving multiplicity at the
first coordinate and then both prescribed
cells at the other. This is smaller by a
power than the minimum degree.

## 8. Lifts, paths and denominator budgets

We use the lift and two-step argument of [Z],
Sections 5.3 and 6. We specify the changes of
scale and all the losses; in particular the
lifting primes need not have the size of the
edge primes. Use the fixed primes \(p_1,p_2\)
of the surviving graph. The lifted bandwidth
and its exponent are
\[
       \mathcal A=(Y/P)p_1p_2,\qquad
       A_*=2+b-t .
\]
At a vertex \(x=(X_1,X_2)\) with common fixed
center \(y\), choose \(K\) modulo \(p_1p_2\)
congruent, modulo \(p_i\), to the nearest
integer to \(p_i X_i-y\).
Then \(\alpha_x=(y+K)/(p_1p_2)\) satisfies
\[
 \begin{split}
  &\|X_i-(p_1p_2/p_i)\alpha_x\|\ll 1/Y,\qquad
       \lambda_{\mathcal A}(\alpha_x)\gtrsim Q^{.95-t},\\
  &s\alpha_x-s'\alpha_z=j_{xz}+O(M/\mathcal A)
                \quad(x\to z\text{ labelled }s,s').
 \end{split}                                                       \tag{22}
\]
The first projection and (13) give the height
bound. The two multiples of the edge difference
by \(p_i\) are within \(O(M/Y)\) of integers;
cross-multiplication is exact by \(PM/Y=o(1)\).
Any interval of length \(O(1/\mathcal A)\)
contains \(O(1)\) lifts, counting vertices, by
projecting to both coordinates.

For a budget \(1\lesssim W\lesssim Q^{1.5-t}\)
and \(1\le q\lesssim W\) we have
\[
 \begin{split}
   \#\{x:\|q\alpha_x\|\lesssim W/\mathcal A\}
       &\lesssim W Q^{-.8},\\
   \#\{q\lesssim W:\|q\alpha_x\|\lesssim W/\mathcal A\}
       &\lesssim W^2/\mathcal A+W Q^{t-.95}
        \lesssim Q^{.6}.
 \end{split}                                                       \tag{23}
\]
The second line is by rank two volume or the
line bound from (22). For the first, (13) on
\(X_1\) gives the stated upper bound for the
first observation. This fixes its center and
\(K\bmod p_1\). There must be an integer \(j\)
within \(O(WP/Y)\) of \(qy\), allowing subpower
enlargements, such that \(j+qK\equiv0\bmod p_1p_2\).
There are \(\lesssim1\) such integers, even in
II where \(WP/Y\) need not tend to zero. For
\(p_2\nmid q\) this gives the other residue of
\(K\) and thus the lift, with bounded multiplicity.
If \(p_2\mid q\), then
\(\|(q/p_2)X_1\|\lesssim W/(p_2Y)\).
Use (13) at budget \(W/p_2\); the saving pays
for the at most \(Q^{.05+o(1)}\) second
observations at \(y,p_2\).

Let \(V_G,E_G\) denote the counts of vertices
and directed edges. Count paths
\(x\to z\to y\) with four distinct edge primes
\(s,s',\ell,\ell'\). The prescribed-label bound
after (21) leaves at least a constant fraction of
the minimum degree in continuations. Select a
dyadic range \([D,2D)\) for the number of paths
between ordered endpoints, retaining \(P_0\)
paths. Then
\[
 V_G Q^{4a-2H}\lesssim E_G Q^{2a-H}
       \lesssim P_0\le 2D V_G^2,\qquad
             Z=M^4/D\lesssim Q^{z_*}.
                                                                    \tag{24}
\]
In particular \(D\gtrsim Q^{.1+t}\).

Here are details of the plane step to fix the
applicability of the row estimates. For
\(U=s\ell,\ V=s'\ell'\), composition in (22)
gives
\[
           U\alpha_x-V\alpha_y-J=O(M^2/\mathcal A),\qquad
              J=\ell j_{xz}+s'j_{zy}.
\]
At fixed endpoints each coprime product pair gives
\(O(1)\) paths, even allowing a repeated prime
within a product. Fix the ordering; the difference
between two middle lifts has its multiples by
\(s',\ell\) within \(O(M/\mathcal A)\) of integers.
As \(M^2/\mathcal A=o(1)\), it is itself within
\(O(1/\mathcal A)\) of an integer. Use the arc
bound in (22). For selected endpoints the
triples \((U,V,J)\) thus span at least two
dimensions by coprimality, and cannot span three:
volume in the preceding coordinates would give
\(D\ll M^6/\mathcal A\), whereas
\(ZM^2/\mathcal A\lesssim Q^{1.5-t+.8-A_*}=o(1)\).
The projected plane bounds as in (18), or
[Z], (6.5), give integers
\[
 \begin{split}
 &1\le q\ll Z,\quad(q,h_x,h_y)=1,\qquad
       |q\alpha_i-h_i|\ll Z/\mathcal A\quad(i=x,y),\\
 &U h_x-V h_y=qJ
          \quad\text{for all paths of these endpoints}.
 \end{split}                                                       \tag{25}
\]
Choose one such triple per pair. These
denominators are unrelated to the original
Farey-cell denominators.

Discard endpoint pairs with nonunit numerators.
Indeed any prime dividing \((q,h_y)\) divides
\(U\), so has size comparable to \(M\).
For each \(x\) there are \(\lesssim Q^{.6}\)
denominators by (23), and \(O(1)\) possible
such prime divisors per \(q\).
Dividing numerator and denominator at \(y\)
by this prime, (23) with budget \(O(Z/M)\)
allows \(\lesssim(Z/M)Q^{-.8}\) choices of \(y\).
The path loss relative to the first term in
(24) is at most exponent
\(2H+.6-.8-a\le-.2\).
The other end is identical.

Put \(\Delta_i=\mathcal A(q\alpha_i-h_i)\)
and \(W_i=q+|\Delta_i|\). Discard whole pairs
with either \(W_i\le\sqrt{\mathcal A}\).
There are \(O(1)\) such reduced approximants
per vertex by the same rank argument for
primitive vectors as in Section 6. Apply (23)
with full budget \(O(Z)\) at the other end;
the loss exponent is at most \(2H-.8\le-.4\).
Thus a fixed fraction of the selected paths
remains.

## 9. The two strict margins

Complete the count using the rows of [Z],
Sections 6.4–6.6. All four path labels are
units modulo \(q\) by (25) and coprimality.
We have
\[
       h_z=\frac{s h_x-qj_{xz}}{s'}
           =\frac{\ell' h_y+qj_{zy}}{\ell}
\]
integral by \((s',\ell)=1\), and a unit modulo
\(q\). On both edges the displacements satisfy
\(s\Delta_x-s'\Delta_z=O(Mq)\) and the
corresponding second relation, so
\(W_x\asymp W_z\asymp W_y\). Group by a dyadic
budget \(W\) of \(W_x\); then
\(\sqrt{\mathcal A}\ll W\ll Z\).
The row at \(q\) uses vertices with a unit
numerator at this comparable budget, and
edges with unit labels satisfying the exact
numerator identity on that edge. All paths
of any retained endpoint pair belong to its
assigned row, including their middle vertices.
Use fixed wide comparison constants. Numerators
are unique since \(Z/\mathcal A=o(1)\).

If \(n_q,E_q,P_q\) are the counts of vertices,
directed edges, and assigned paths at this \(W\),
then
\[
 n_q\lesssim W Q^{-.8},\quad
 \sum_q E_q\ll E_G(1+W^2/(M\mathcal A)),\quad
 P_q\ll E_q\sqrt{n_q}\frac{M^4}{W\sqrt D}.                        \tag{26}
\]
The first is (23). For the second, an edge from
\(x\) imposes \(s h_x\equiv q j_{xz}\bmod s'\),
an index \(s'\) condition on \((q,h_x)\).
Count by volume in \((q,\Delta_x)\) with
covolume \(s'\mathcal A\), or use primitivity
on a line.

The last estimate is the rotation count of [Z],
Lemma 6.1. We recall it to check the budget.
Between fixed row endpoints, primitive paths
(coprime products) in the row number \(O(L_*)\),
where \(L_*=M^4/W\gg D\). Compare with products
\(U_0,V_0\) of one such path. The determinant
\(UV_0-U_0V\) is a multiple of \(q\), bounded
by \(O(M^4 q/W)\), by the exact numerator
identity and by eliminating \(\Delta_y\) from
\(U\Delta_x-V\Delta_y=O(M^2q)\).
Each determinant gives \(O(1)\) product pairs
since the reference products are coprime and
of size comparable to \(M^2\); use Section 8
for path multiplicity. Requiring a common prime
between the two first products or the two second
products leaves \(O(1+L_*/M)=o(D)\) paths,
because the prime is a unit modulo \(q\)
dividing the determinant, and
\[
    L_*/(M D)=Z/(WM)
         \lesssim Q^{1.5-t-A_*/2-.4}\le Q^{-.1}.
\]
At a middle vertex \(z\), the assigned path
count \(P(z)\) is at most the square of the
row outdegree by reversal. Pair each path
through \(z\) with paths of its assigned endpoints
avoiding the common primes just counted. This
gives \(\gg D P(z)\) pairs. Rotating them gives
two primitive paths from \(z\) to their other
middle vertex, one through each endpoint.
Indeed if the two paths have labels
\((s,s',\ell,\ell')\) and \((t,t',f,f')\),
the rotated product pairs are
\((s't,st')\) and \((\ell f',\ell'f)\);
the exclusions give coprimality. The two rotated
paths recover the pair. Thus
\(D P(z)\ll n_q L_*^2\). Taking the geometric
mean of the two bounds and summing over \(z\)
gives (26).

Finally divide the sum in (26) by
\(E_G Q^{2a-H}\), obtaining the upper bound
\[
       \lesssim Q^{H-.4}\sqrt{Z/W}
                         \left(1+\frac{W^2}{M\mathcal A}\right).
\]
The exponent of the first term is at most
\[
        H-.4+(1.5-t-A_*/2)/2\le-.05 .
\]
That of the second is at most
\[
 H-.4+2(1.5-t)-.4-A_*
       \le\begin{cases}-t &\text{in I},\\
                       -.1 &\text{in II}.
         \end{cases}                                               \tag{27}
\]
These are strict in both cases. In I the
coarsening takes \(t\) from the exponent of the
denominator budget and from that of the lift,
but the budget enters twice. In II the larger
fixed primes increase the lift exponent by
\(.1\) without increasing the budget. Summing
over the logarithmically many choices of \(W\)
contradicts (24). This excludes both remaining
configurations, proving the strict savings for
(7) and (8), and therefore Theorems 1 and 2.

## 10. Inputs and distinctions

* [D] The external primitive Dirichlet critical-line
  theorem, including conductor one, OpenAI family 384,
  commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  It enters through the analytic estimates of [P].
  This paper does not rebuild that theorem.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang,
  *A mean-square estimate for the binary Goldbach
  problem under Dirichlet GRH*, Hexagon
  2612.01454v1, Theorem 1.1 and Sections 2–6.
  This is the version used for equation numbers.
  The updated author list in the project at commit
  af617a84fae60f3c40e6e54e99ffe2a9232678f4
  adds Z. Wang as fourth author. The whole-range
  \(19/8\) bound, bilinear lattice test, prime
  dilation sampling, graph exchange, lift,
  path planes and row count are theirs.
* [P] Note 80, *A positive semiprime comparison for
  the ordinary Goldbach error*, SHA-256
  35af037ecb7d2c2c6b8bc97d8c1dd0bfedc9198b8ebe3b27f11964512719b7ab.
  Its comparison retains the sum of the two
  bands on each side. It uses Note 79r1
  (including its consecutive prime dilations),
  Note 64r1, [Z] and [D], as specified there.
  For the full interval the present mixed result
  is for the two different bands; neither
  same-band squared sum is proved smaller than
  the old exponent on that interval.

For context, Section 1.2 of [Z] discusses
exceptional-set estimates on short intervals.
Counting integers without representations is
different from summing squared deviations with
either sign, even at represented targets.
The fixed-modulus prime variance inputs discussed
in Section 2.1 of [Z] concern linear sums, not
the restriction of the squared binary error to
one target progression. The bounds here are not
a pointwise estimate, a new nonrepresentation
record or a resolution of the original signed
B22 problem.

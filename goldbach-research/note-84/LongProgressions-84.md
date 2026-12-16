# A quantitative saving on long progressions for the binary Goldbach error

**Research note 84.** 16 December 2026 UTC. AI-assisted paper draft.

We give a saving of \(\eta/16\) at the
ordinary \(19/8\) exponent on a progression
of \(N^{1-\eta}\) targets for \(0<\eta\le 2/35\),
up to arbitrarily small losses. The same
holds with arbitrary bounded weights on
two integer labels of size up to the cube
root, with the corresponding main terms.
This treats the long progressions for which
the square-root dependence in Note 83 does
not yet give the stronger estimate. We use
the external primitive Dirichlet critical-line
theorem [D]. As \(\eta\) decreases to zero,
the saving tends to zero.

## 1. Statement

Let \(N\) be a large integer and take a
progression \(\mathcal P\) of \(L\) distinct
integers in \([N,2N]\), with no additional
restriction on its starting point or step.
Use \(\lesssim\) for a bound with factor
\(O_\epsilon(N^\epsilon)\) for every fixed
\(\epsilon>0\), also allowing fixed record
complexities in the implicit constant.
Write \(\Lambda\) for the von Mangoldt function
and let
\[
 \mathfrak S(n)=\prod_{p\mid n}\frac{p}{p-1}
               \prod_{p\nmid n}\left(1-\frac1{(p-1)^2}\right)
\]
with both products over primes. Put
\[
        B(N,L)=N^{7/3}+
            \min\{N^{19/10}\sqrt L,\ N^{37/16}L^{1/16}\}.
\]

**Theorem 1.** Using [D],
\[
 \sum_{n\in\mathcal P}
 \left|\sum_{k+j=n}\Lambda(k)\Lambda(j)-n\mathfrak S(n)\right|^2
                            \lesssim B(N,L) .                    \tag{1}
\]
The inner sum is ordered with positive
integer variables. The same estimate applies
to the weighted discrepancies of [T] (Note 83),
Theorem 2, including its full disjoint-box norm.

Here are the definitions for that extension.
For \(1\le a,b\le(4N)^{1/3}\), either sign
\(s=\pm1\), and any interval
\(I\subset\{x\in[1,4N]:s(n-x)\in[1,4N]\}\)
with arbitrary endpoint conventions, set
\[
 \begin{split}
 H_{a,b}(n)&=
  \begin{cases}
  g\mathfrak S(abn/g^3)/(ab)&(a,n)=(b,n)=(a,b)=g,\\
  0&\text{otherwise},
  \end{cases}\\
 D_{a,b}(n,I)&=
      \sum_{\substack{ak+s b j=n\\ak\in I\\1\le b j\le4N}}
                     \Lambda(k)\Lambda(j)-|I|H_{a,b}(n).
 \end{split}
\]
Parentheses in arithmetic arguments indicate
gcd. Either \(\Lambda\) in the sum may be
restricted to primes. For each label \(a\)
take a list of coefficients and vectors
\(u_{a,i},x_{a,i}\), for \(b\) a list
\(v_{b,h},y_{b,h}\), each record having
one activity interval of targets. The lists
are fixed over the target range and of
polynomial size; at each label the sum of
absolute coefficients is at most
\((\tau(a)\log(2N))^C\) or the analogue for
\(b\), where \(\tau\) counts divisors.
The vectors have a fixed dimension.
In each coordinate distinct values of the
sums of two vectors are separated by at least
\(N^{-C}\) and bounded in absolute value by
\(C\log(2N)\), for fixed \(C\).
Then the extension just stated is
\[
 \sum_{n\in\mathcal P}\sup_{\mathcal I_n}
 \sum_{I\times J\in\mathcal I_n}
 \left|\sum_{a,b}D_{a,b}(n,I)
        \sum_{\substack{i,h\ {\rm active}\\ x_{a,i}+y_{b,h}\in J}}
                 u_{a,i}v_{b,h}\right|^2
                         \lesssim B(N,L) .                       \tag{2}
\]
Here \(\mathcal I_n\) ranges over finite
pairwise disjoint product boxes with \(J\)
a product of intervals. The choices of sign
and of the two long weight types can also
be maximized at each target. For (1), use
\(a=b=1,\ I=[1,n-1]\) and \(s=1\); the
rounding to \(n\) in the predicted length
costs \(\lesssim 1\) per target.

Writing \(L\le N^{1-\eta},\ 0\le\eta\le1\),
the saving at \(19/8\) before the subpower
loss is at least
\[
       \min\left\{\frac1{24},
           \max\left(\frac\eta{16},\frac\eta2-\frac1{40}\right)
                 \right\}.
\]
The crossover is \(\eta=2/35\), and the
\(7/3\) exponent starts at \(\eta=2/15\).
The bound in [A] (Note 81) already saves
an unspecified positive power in (1) for
each fixed \(\eta>0\) on \((N,2N]\).
Note 83 gives the first expression in the
minimum defining \(B\), plus \(N^{7/3}\),
for (1) and (2). The whole-range bound in (1)
belongs to Zhou and collaborators [Z]; the
weighted version of that bound is [W] (Note
82r1). We do not improve the whole-range
exponent here.

## 2. Frequency criterion

Use the circle with probability measure,
\(e(x)=\exp(2\pi i x)\) and \(\|x\|\)
the distance to the integers. Define
\[
  \lambda_Y(x)=\min_{q\ge1}(q+Y\|qx\|),
  \qquad\mathfrak d_N=\{x : \lambda_N(x)\ge N^{1/3}/10\}.
\]
Put
\[
   F(x)=\sum_{\substack{a\sim A,\ k\sim P\\ k\in I',\ ak\in K}}
                      u_a\Lambda(k)e(akx),
\]
with half-open dyads of factor two,
\(|u_a|\lesssim1,\ 1/2\le A\ll N^{1/3},\
AP\ll N\), and intervals \(I',K\) with
\(K\subset[1,4N]\). For \(1\le Y\le2N\)
and a positive integer \(d\le4N/Y\) put
\[
 {\cal V}_{d,Y}(f)=
       Y\sum_{J\in\mathcal J_Y}
           \left(\int_{\{x:\,d x\bmod1\in J\}}
                        |f(x)|^2\,dx\right)^2
\]
where \(\mathcal J_Y\) is the partition of
the circle into \(\lceil Y\rceil\) equal
half-open cells.

**Proposition 2.** With [D], uniformly,
\[
             {\cal V}_{d,Y}({\bf1}_{\mathfrak d_N}F)
                     \lesssim N^{7/3}+N^{37/16}Y^{1/16}.         \tag{3}
\]
Indeed (3) together with [T], (11), implies
Theorem 1 by precisely [T], Section 7.
The progression kernel uses \(Y\le L\).
The error between the full residual and
the minor wave in [W], (29), has ordinary
fourth moment \(\lesssim N^{7/3}\), hence
the same bound in \({\cal V}\) by Cauchy.
For clarity, [T], (25), bounds the squared
progression coefficients of a product by
the supremum over \(Y\le L\) of the geometric
mean of the two folded moments, up to subpowers.
Its block form is the one used for (2).
The quadratic comparison [W], (31), the
completion, the rounding and the removal of
proper powers already cost \(\lesssim N^{7/3}\)
over the full interval. The simultaneous box
argument in [W], Section 9, uses one global
dual normalization over the retained targets,
blocks and boxes, not a separate normalization
per target. Thus we need only prove (3).

## 3. The range left by the square-root bound

Suppose (3) fails. Pass to sequences and
subsequences, and write exponents to base
\(Q=\sqrt N\), so an exponent \(a\) means
\(Q^{a+o(1)}\). In exponent arguments we use
\(\lesssim,\gtrsim\) up to subpowers on this
sequence. By failure there is a fixed positive
excess in the exponent. All selections below
are among logarithmically or subpower many
classes. We can retain exponents at such
selections. A bound stated to be strict
always concerns limiting exponents.

Use the level and occupancy construction in
[T], Section 4. We record the exact output.
At a level \(H\le|F|<2H\) on \(\mathfrak d_N\)
take a maximal \(1/N\)-separated sample.
Group the sample according to the cells of
\(d x\) in \(\mathcal J_Y\), and retain cells
with a common dyadic occupancy \(\Omega\).
Use \(\Theta\) for the retained points,
\(R=|\Theta|\) and \(T=N/Y,\ U=H^2/N\).
As in [T], (12), the level costs at most a
logarithmic factor times the largest such
\[
                          E=Y R\Omega U^2 .
\]
Indeed the sample neighborhoods meet boundedly
many cells under the map \(x\mapsto d x\);
\(\Omega\ll T\) by separation since \(d\le4T\).
By Parseval and the fixed excess we can select
a level with \(H\) exceeding \(N^{2/3}\)
by a fixed power and \(E\) exceeding the right
side of (3) by a fixed power. Here one uses
the triangle inequality for the fourth root
of the folded moment. In particular \(P\ge A\).

Use exponents as follows:
\[
 \begin{array}{c|cccccc}
    &T &\Omega & H & U &R & AP\\ \hline
 \text{exponent}&t&t-e&3/2-v&g=1-2v&\rho=1+2v-u&2-c .
 \end{array}
\]
The letter \(e\) without an argument here is
an exponent. By the additive large sieve
\(R H^2\lesssim NAP\). By [T], (13), we have
\[
 \begin{split}
  &\lambda_N(x)\gtrsim Q^g\qquad (x\in\Theta),\\
  &\#\{x\in\Theta:\|q x\|\lesssim W/N\}
               \lesssim W Q^{-g}
                \qquad(1\le q\lesssim W,\ 1\lesssim W\lesssim N).
 \end{split}                                                       \tag{4}
\]
These estimates use [D]. Dirichlet approximation
gives \(\lambda_N\ll Q\), hence \(v\ge0\).
Since \(E\) has exponent \(5-u-2v-e\),
\[
       0\le c\le u,\quad 0\le e\le t,\qquad
       u+2v+e<\min(1/3,\,1/4+t/16).                             \tag{5}
\]
The estimate for \(E\) itself in [T], (24),
has upper exponent \(\max(14/3,24/5-t/2)\).
Consequently
\[
             0\le t<4/35,\qquad
             \Delta=1/20+t/16<2/35.                             \tag{6}
\]

Select a denominator dyad of reduced
\(a_x/q_x\) with \(q_x\ll Q\) and
\(\|x-a_x/q_x\|\ll1/(q_x Q)\),
retaining the exponent of \(R\).
These fractions exist by Dirichlet
approximation; the numerator is taken
modulo the denominator. The denominator
exponent \(r_0\) satisfies
\[
               1-u\le r_0\le1,\qquad
               \lambda_N(x)\gtrsim Q^{r_0} .                    \tag{7}
\]
Indeed each denominator allows
\(\lesssim Q^{1-g}\) observations by (4).
For the height use the spacing between two
distinct reduced fractions: a height smaller
than a sufficiently small constant times
\(q_x\) forces the same fraction, impossible
with a smaller denominator. After thinning,
retain **all original cells and occupancies**
for (4) and for the nonconcentration tests of
[T], (14). Use only those cells with some
retained point for any height test using (7).

## 4. A longer forbidden interval

Take the phases \(\overline{F(x)}/|F(x)|\)
on the thinned sample of (7). As in [T], a
product polynomial is retained if its pairing
with these phases has modulus \(\gtrsim R H\).
Write \(X_0\asymp AP\) for its length parameter.
Consider a group of variables of total scale
\(M_0\) of exponent \(p\) from such a product,
so that [T], (15), holds with \(M_0\) and
\(X_0/M_0\) as the two scales. Coefficients
on each group are bounded by subpowers.
We claim the following range is impossible:
\[
          L_0\le p<U_*,\qquad
      L_0=1/2-7t/8-2c,\quad U_*=g-e+c .                          \tag{8}
\]

Indeed for \(p<U_*\le1+c\) we have \(M_0/Y\)
small by a power, by (5)–(6). Apply [T],
Section 5. All the collision lower bounds
there use only the retained fine points,
and the upper bounds use at most \(O(\Omega)\)
points per original cell, the bound
\(O(R/\Omega)\) on the original cell count,
and the local tests for the full set. Thus the
selection for (7) does not affect the proof.
For the chosen \(r=(m,d)\), where \(m\)
is the integer in the group of size \(M_0\),
put \(P_0=M_0/r\) as there.

The full-rank case gives
\(U\Omega Y\lesssim X_0 M_0/r^2\),
forcing \(p\ge U_*\). In rank one,
\(E\lesssim NX_0\sqrt{Y/(M_0r)}\).
We would have
\(19/4-t/16<5-c-(t+p)/2\), or \(p<L_0\).

We give the additional rank-two test,
which is needed since \(p\) could exceed
\(2/3\). Write \(K_0\) for the dyadic count
of lattice points in [T], (19)–(20).
By (19) there and the bound \(O((R/\Omega)^2)\)
on pairs of cells,
\[
 K_0\gtrsim\frac{U M_0^2\Omega}{X_0r},\qquad
 Z=P_0^2/K_0\lesssim\frac{X_0}{r\Omega U}.
\]
At a fixed coarse center \(X\), use volume
or the shortest vector bound on
\((q,Y(qX-h))\) to bound the number of
denominators in [T], (20), by
\[
            D\lesssim Z^2/Y+Z T/U.
\]
This uses \(\lambda_Y(X)\gtrsim U/T\)
from [T], (14). The same (14) bounds the
partners per denominator; \(Z\ll Y\) as in
[T], Section 5. Hence [T], (22), gives
\[
          E\lesssim N X_0 D/r.
\]
The exponents in \(D\) are at most
\(4v-2c-t+2e,\ 4v-c+e\), respectively.
Thus \(E\) has upper exponent
\(4+4v-2c+e<14/3\), contradicting our
choice. This proves (8).

Expand \(\Lambda\) and separate the interval
tests as in [T], Section 6, retaining the
arbitrary \(a\) as one variable. We use the
40-term Heath-Brown identity with Möbius
slots cut at \(N^{1/32}\). The sum of the
length exponents of the atoms is \(2-c\).
Every atom has exponent at most \(2/3\):
this holds directly for the arbitrary and
Möbius atoms, and for the flat and logarithmic
ones it is the elementary geometric-sum test
of [T], Section 6, applied before separation.
Truncated Perron at half-integers then separates
all product comparisons with logarithmic cost.
Thus (8) applies to **every** subset of atoms.
We can return to the retained box before
separation for a further ordered factorization;
the tests then apply to its refined atoms,
after another retained separation, with the
same product length. We explain the one
such factorization below.

## 5. Extracting a prime in the thinned sample

All individual exponents are below \(U_*\)
since \(U_*>3/4-t/16>2/3\). Hence each is
strictly below \(L_0\). Merge groups as long
as two have sum below \(L_0\). At termination
each pair has sum at least \(U_*\).
There are exactly five groups: four could
not give total \(2-c\), since \(4L_0\le2-c\)
and each group is strictly smaller than
\(L_0\); six would give a total at least
\(3U_*>2\).

Write
\[
 \begin{split}
 w&=2v-1/5,\quad w'=w+e,\quad
 \nu=1+2v=6/5+w,\quad g'=g-e=4/5-w',\\
 &\qquad U_*=g'+c,\qquad 7c/5\le w',\quad u+w'<\Delta .
 \end{split}                                                       \tag{9}
\]
The lower bound on \(w'\) is by averaging
the pair constraints, and the last inequality
is (5). We do **not** require \(w\ge0\).

Of the first two groups in increasing order
choose one not containing the arbitrary atom
\(a\); write \(h_0\) for its exponent.
As in [W], Section 4,
\[
            (4U_*-2+c)/3\le h_0\le(2-c-U_*)/3.
\]
The lower bound holds for every group by
summing its four pair tests; for the upper
bound use the two smallest together and
then the other three. Every subset of the
chosen group with exponent \(x\le1/4\)
can be added to any other group without
reaching \(U_*\), by \(1/4+L_0\le U_*\).
Since some other group has size at least
\(U_*/2\), (8) gives
\(x<L_0-U_*/2\le1/8\).
Every subset of exponent \(x>1/4\) instead
has \(x\ge(4U_*-2+c)/3\): the other four
groups each exceed \(.32\) by their lower
bound and (6), (9), so adding any one to
this subset exceeds \(L_0\). Sum the tests.

There is one atom of exponent above \(1/4\).
If none existed, accumulate atoms until first
reaching \(1/8\), which is impossible by the
subset test. Two are excluded by the upper
bound on \(h_0\). This atom is flat or
logarithmically weighted. As in [Z], Section
4.1, use its ordered prime factorization with
multiplicity and stop at the first prime
making the prefix at least \(Q^{1/7}\).
Keep the old dyad, the order comparisons
(using extreme prime factors of the pieces
and separate unit cases) and the stopping
test. The initial and remaining products have
exponents at most \(1/7,\ h_0-1/7\), both
below \(.32\). Select refined dyads and
separate the tests, keeping the pairing.
This is possible by the triangle inequality:
the factorization is unique, a log weight
splits into a sum of three logs, and product
or single-key comparisons separate with
logarithmic cost. For the latter, rank the
keys with ties in the required order, and
use the discrete Fourier series of an interval
of rank differences, whose absolute mass is
logarithmic by geometric summation.

Apply the subset test again within the same
group: the large atom must now be the crossing
prime. Its dyad \(M\) has exponent
\[
     m=2/5+d_0,\qquad
                (5c-4w')/3\le d_0\le(w'-2c)/3 .                 \tag{10}
\]
In particular \(.32<m<.42\).
The result of this extraction, putting
\(B_0=N/M\), is
\[
          RH\lesssim \sum_x\sum_{p\sim M}|C(px)|,\qquad
       C(y)=\sum_{k\ll B_0} b_k e(ky),\quad |b_k|\lesssim1 .    \tag{11}
\]
Here and below \(p\) is prime in such a sum
and \(x\) runs over the thinned sample.
Divisor bounds after collecting and separation
give one polynomial \(C\) common to all primes
and observations.

### Prime sampling

We give details of the use of [Z], (4.3)–(4.5),
including the effect of \(w'\) rather than
\(w\). We have
\[
  2m<r_0,\quad 2(r_0-m)<2-m<2r_0,\quad
  m-2v-2u\ge 1/5-2\Delta-w'/3>0
\]
by (6)–(7), (9)–(10). Put
\(W_0=Q^{1-r_0+o(1)}\ge1\), chosen to
bound the widths in units of \(1/B_0\)
about \(pa_x/q_x\). For each center \(b\)
the sum of squared values of \(C\) at
\(1/B_0\)-separated samples within
\(O(W_0/B_0)\) of \(b\) is bounded by
\[
  J(b)=C_1 B_0\int_{\|z-b\|\le C_1W_0/B_0}
              (|C(z)|^2+|C'(z)/B_0|^2)\,dz
\]
with \(C_1\) sufficiently large, by local
Sobolev and bounded overlap. The additive
large sieve applied at each shift gives
\(\sum_b J(b)\lesssim W_0(B_0+R_0^2)B_0\)
on distinct reduced fractions of denominator
at most \(R_0\). Use a subpower enlargement
if needed in \(R_0\) or \(W_0\).

First remove \(p\mid q_x\). There are
\(O(R)\) such pairs, and at most
\(\lesssim M Q^{2v}\) per reduced fraction:
the new denominator is \(q_x/p\), and (4)
applies to each original denominator.
Thus by Cauchy and the bound on \(J\) with
denominator exponent \(r_0-m\), the removed
sum has square
\(\lesssim R M Q^{2v}W_0 B_0^2\).
Next for fixed \(q\) count distinct
\((a,p)\) at an image \(pa\bmod q\),
with \(a/q\) an occurring fraction.
The sum of squares of the multiplicities
on images of multiplicity at least two,
over all \(q\), is
\(\lesssim Q^{r_0+4v}\).
Indeed distinct pairs giving the same image
use different unit numerators, and each pair
of numerators gives at most one prime pair:
the determinants are multiples of \(q\)
of size \(O(M^2)=o(q)\), and distinct primes
are coprime. Use (4) for the numerator count.
At one \((a,p)\) the \(O(W_0)\) samples have
separated dilates at scale \(1/B_0\).
Therefore by Cauchy the squared cost of
deleting all repeated images is
\[
                 \lesssim W_0 Q^{r_0+4v} W_0 Q^{2r_0} B_0 .
\]
Both deletions save fixed powers against
\((RH)^2\) by the inequalities above.

The remaining sum of squared samples is
\(\lesssim W_0 Q^{2r_0} B_0\), now with
just one \((a,p)\) per image. Take a common
dyadic level of \(|C(px)|\) retaining the
sum in (11), discarding values below one,
and thin to the number of incidences needed
to reach the exponent of \(RH\). Write the
level exponent \(3/2-v-m+\sigma\).
Then
\[
 \begin{split}
   &0\le\sigma\le u-1+r_0\le u,\\
   &\#\{(x,p)\}=Q^{\rho+m-\sigma+o(1)},\\
   &\#\{\text{occupied cells of }px\}
                         \lesssim Q^{\nu-2\sigma}.
 \end{split}                                                       \tag{12}
\]
The first line uses the trivial pair count
and the squared sample bound. The last uses
the large sieve at one sample per occupied
cell of \(\mathcal J_{B_0}\), in a bounded
number of separated colors, giving sum of
squares \(\lesssim B_0^2\). No lower degree
at each individual observation is needed.

## 6. Folding the incidences at incomplete occupancy

Write \(\delta=t-e\), the exponent of the
original occupancy. Discard primes dividing
the step \(d\), costing \(O(1)\) per fine
point, negligible by (10), (12).
Replace each \(x\) in (12) by the center
\(X\) of its cell of \(d x\). There are
\(\lesssim Q^{\rho-\delta}\) such centers,
separated at scale \(1/Y\).
Equations (4), (7) give
\[
 \begin{split}
 &\lambda_Y(X)\gtrsim Q^{1-u-t},\\
 &\#\{X:\|qX\|\lesssim W/Y\}
                  \lesssim W Q^{-g'}
       \qquad(1\le q\lesssim W,\ 1\lesssim W\lesssim Y).
 \end{split}                                                       \tag{13}
\]
Indeed \(\lambda_N(x)\ll T\lambda_Y(X)\).
For the second line every one of the
original \(\asymp\Omega\) points satisfies
\(\|qd x\|\lesssim W T/N\); divide the
bound in (4) by \(\Omega\). This accounts
for \(g'=g-e\).

Form the coarse incidence \((X,p)\) with
center \(y_p(X)\) the center of the cell of
\(pX\) in \(\mathcal J_{Y/M}\). It lies within
\(O(M/Y)\) of \(d\) times the fine center of
\(px\). One fine center can thus be used
at \(O(1)\) coarse dilate centers, and a
coarse dilate center uses \(O(T)\) fine
centers by spacing. Select a dyad for the
number of distinct fine centers used there,
then a dyad for the multiplicity of each
coarse incidence, retaining the full exponent
of fine incidences. Use \(h,k\) for these two
exponents, respectively. We have
\[
            0\le k\le h\le t,\qquad k\le\delta.                 \tag{14}
\]
Indeed at fixed \(X,p\) the multiplicity is
at most the original occupancy up to constant
factors. With the fine center fixed as well,
two possible fine points have difference \(z\)
with \(\|dz\|\ll1/Y,\ \|pz\|\ll M/N\).
As \(M/Y=o(1)\), the nearest integers
cross-multiply exactly, and \((p,d)=1\)
gives \(\|z\|\ll1/N\). Use separation. Hence
the retained **distinct** coarse incidences
and dilate centers have the bounds
\[
  i=\rho+m-\sigma-k\quad\text{for the incidence exponent},
  \qquad \#\{y_p(X)\}\lesssim Q^{\nu-2\sigma-h}.                \tag{15}
\]
The latter uses the center count before the
second selection, just as in [A], Section 5.

If \(n_{y,p}\) denotes the multiplicity
of a center and a prime, then
\[
                  \sum_{y,p}n_{y,p}^2
                             \lesssim M Q^{\rho-\delta}.
\]
Use [A], (16), with the new observation count.
Indeed a normalized Fejér majorant of length
a small constant times \(Y/M\) detects pairs
with \(\|p(X-X')\|\ll M/Y\). The zero
frequency fits the bound because
\(\rho-\delta<2-t-m\) by (5), (6), (10).
The other frequencies are integers \(jp\ll Y\)
in absolute value with subpower multiplicity;
the dual additive large sieve gives the result.
Consequently we can keep exponent \(i\) with
\[
                     n_{y,p}\lesssim Q^{\sigma+k-\delta}
                                 \lesssim Q^\sigma              \tag{16}
\]
by discarding above a large constant times
the second moment bound divided by the count.
A negative upper exponent would already
be a contradiction.

## 7. Exchange graph

We give the exponents for the same-family
exchange graph of [Z], Section 5, and [A],
Section 7, now allowing \(t,e>0\), \(w<0\)
or \(d_0>0\). At each selection use the same
incidences in both roles. Select a dyad for
degrees at primes and then one for degrees
at dilate centers, keeping exponent \(i\).
Denote the exponents for the counts of selected
primes and centers by
\[
           m-\pi,\qquad n=\nu-2\sigma-h-f,\qquad \pi,f\ge0.
\]
Here \(n\) is an exponent only. The degree
upper exponents are \(i-m+\pi,i-n\),
respectively, using the first prime count
even after the second selection.
For different \(p,p'\) let \(v_{pp'}\) count
ordered pairs of observations \(X,X'\) with
these labels reaching the same center. Take
zero on the diagonal. Then
\[
 \begin{split}
 \sum_{p,p'}v_{pp'}&\lesssim Q^{m_0+2m},\qquad
 \sum_{p'}v_{pp'}\lesssim Q^{m_0+m+\pi},\\
       m_0&=2i-n-2m=\nu-2u-2k+h+f .
 \end{split}                                                       \tag{17}
\]

Count walks \((s,X,p)\) with distinct
incident labels \(s,p\). By Cauchy over \(X\)
their lower exponent is \(l_1=2i-\rho+\delta\),
since \(i-(\rho-\delta)\ge m-\sigma>0\).
Pairing at the same \(s\) and the same center
of the fixed label \(p\) gives a lower
exponent
\[
 \begin{split}
 l_2&=2l_1-(m-\pi+n)\\
    &=\nu-2u+3m-2\sigma-4k+2\delta+\pi+h+f .
 \end{split}
\]
The coincident fixed labels cost at most
\(Q^\sigma\) up to subpowers per walk by (16),
and \(l_2-l_1\ge m-u>\sigma\), so the bound
holds with \(p\ne p'\). More explicitly, if
the actual walk count is larger, its Cauchy
lower bound grows quadratically and the
deletion cost only linearly.

Select one dyad of \(v_{pp'}\) among these
records, preserving the bound. For exponent
\(m'\) of the dyad put
\[
              \xi=(m'-m_0-2\pi)_+,\qquad
              m_G=m_0+2\pi+\xi ,
\]
where the positive part takes the maximum
with zero. The symmetric list of fixed pairs
in the dyad has degree
\(\lesssim Q^{m-\pi-\xi}\) by (17) and the
prime count. Write the record apart from \(s\)
as
\[
                 (y_s(X),y_s(X'),p,p')=(y,y',p,p').
\]
At fixed record data and \(s\) there are
\(\lesssim Q^\sigma\) choices: use (16) on
the first observation, then the two cells
on the second. Distinct primes with their
cells determine \(O(1)\) observations by
cross-multiplication and spacing, since
\(M^2/Y=o(1)\).

Since \(\|py-p'y'\|\ll M^2/Y\), the Fejér
argument of [Z], (5.4), bounds the number
of possible record data by exponent
\[
 \begin{split}
 e_*&=n+2m-\pi-\xi+\lambda,\\
 \lambda&=(n-2+t+2m-\pi)_+\\
        &=(w'+2d_0-2\sigma+\delta-h-f-\pi)_+\\
        &\le\lambda_0+\delta-k,\qquad
        \lambda_0=(w'+2d_0-2\sigma)_+\le 5w'/3 .
 \end{split}                                                       \tag{18}
\]
Indeed use a normalized majorant of length
a small constant times \(Y/M^2\). The zero
term costs at most the fixed-pair count times
the squared center count divided by the
length. For nonzero frequencies apply
\(2|ab|\le|a|^2+|b|^2\) and the degree
bound on fixed pairs; frequencies \(jp\)
are bounded by \(O(Y/M)\) with subpower
multiplicity. Use the dual additive large
sieve at that resolution. These two costs
give (18) exactly as upper exponents.

Pairing at the same record data gives lower
exponent \(2l_2-e_*\), still with distinct
moving labels \(s,s'\), because
\[
     l_2-e_*\ge m-2u-\lambda_0>\sigma
\]
by (9), (10), (14), (18). In fact
\(m-2u-\lambda_0-\sigma\ge .4-3\Delta\).
For fixed \(p,p'\) use the \(v_{pp'}\)
pairs as vertices. Each pair of records
gives an edge between two vertices with
labels \(s,s'\), meaning that in each
coordinate these two labels produce the
same moving center. The edge with the labels
recovers both records; reversal swaps the
labels. All four primes \(p,p',s,s'\) are
distinct.

By (17), choosing a graph of at least average
degree and pruning as in [A], Section 7,
gives one nonempty graph of order at most
\(Q^{m_G+o(1)}\) and minimum outdegree
\(\gtrsim Q^{2m-H_G}\), where
\(2m-H_G=2l_2-e_*-(m_0+2m)\).
Thus, putting \(z_*=m_G+2H_G\),
\[
 \begin{split}
 H_G&=2u+2\sigma+6k-4\delta-2h-2f-3\pi-\xi+\lambda,\\
 z_*&=\nu+2u+4\sigma+10k-8\delta-3h-3f-4\pi-\xi+2\lambda .
 \end{split}                                                       \tag{19}
\]
A prescribed moving label at a vertex costs
at most \(\lesssim Q^{m+\sigma}\) edges:
choose the other label, then apply (16)
and the two-cell observation count as above.
This is smaller than the minimum degree by
a power, as checked next.

## 8. The lift and the two losses

We verify all margins of the path count
at this scale. We use the method of [Z],
Sections 5.3 and 6, in the notation of [A],
Sections 8–9. By (14), (18), (19),
\[
 \begin{split}
 H_G&\le 2u+2\sigma+\lambda_0
              < 1/5+t/4-7w'/3,\\
 z_*&\le6/5+w'-t+2u+4\sigma+2\lambda_0
              < 3/2-5t/8-5w'/3 .
 \end{split}                                                       \tag{20}
\]
The first line uses \(5k-3\delta-2h\le0\).
The second uses \(8k-6\delta-3h\le-\delta\)
and \(\nu-\delta=6/5+w'-t\). In particular
incomplete occupancy does not weaken the
coefficient of \(t\) here. The strict signs
use \(u+w'<\Delta\). We have
\[
        H_G+\sigma<m,\qquad z_*<4m,\qquad z_*<2-t-m .            \tag{21}
\]
For the first use \(5\Delta<.4\) and (10).
For the second, if \(\lambda_0=0\) then
\(z_*-4m\le-.4+6\Delta-t+w'/3<0\);
otherwise substitute the positive expression
to get \(z_*-4m\le-.4+2\Delta-t+w'<0\).
For the third use \(m\le.4+w'/3\) and
\(3t/8<.1\).

Write \(p_1,p_2\) for the fixed primes of the
graph and put
\[
       \mathcal A=(Y/M)p_1p_2,\qquad A_*=2+m-t
\]
for the lifted bandwidth and its exponent.
At a vertex \(x=(X_1,X_2)\) with common fixed
center \(y\), choose \(K\) modulo \(p_1p_2\)
congruent modulo \(p_i\) to the nearest
integer to \(p_iX_i-y\). Put
\(\alpha_x=(y+K)/(p_1p_2)\).
Exactly as in [A], (22),
\[
 \begin{split}
   &\|X_i-(p_1p_2/p_i)\alpha_x\|\ll1/Y,\qquad
                \lambda_{\mathcal A}(\alpha_x)\gtrsim Q^{1-u-t},\\
   &s\alpha_x-s'\alpha_z=j_{xz}+O(M/\mathcal A)
              \qquad(x\to z\text{ with labels }s,s').
 \end{split}                                                       \tag{22}
\]
Use (13) for the height. For the second line
both multiples by \(p_1,p_2\) lie within
\(O(M/Y)\) of integers and \(M^2/Y=o(1)\);
\(j_{xz}\) is integral. Every interval of
length \(O(1/\mathcal A)\) has \(O(1)\) lifts
with multiplicity by projection to the
two separated observations.

For \(1\lesssim W\lesssim Q^{z_*},\
1\le q\lesssim W\), the analogues of
[A], (23), are
\[
 \begin{split}
  \#\{x:\|q\alpha_x\|\lesssim W/\mathcal A\}
                       &\lesssim W Q^{-g'},\\
  \#\{q\lesssim W:\|q\alpha_x\|\lesssim W/\mathcal A\}
               &\lesssim W^2/\mathcal A+W Q^{t-1+u}
                       \lesssim Q^{.6}.
 \end{split}                                                       \tag{23}
\]
The second line follows by volume or the
height bound in (22). Indeed
\(2z_*-A_*\le.6-t/4-2w'\) and
\(z_*+t-1+u\le.55+7t/16\le.6\).
For the first line use (13) on \(X_1\).
It prescribes \(y,K\bmod p_1\). Some integer
within \(\lesssim WM/Y\) of \(qy\) must
equal \(-qK\bmod p_1p_2\), with boundedly
many choices by (21). If \(p_2\nmid q\) this
determines \(K\). Otherwise
\(\|(q/p_2)X_1\|\lesssim W/(p_2Y)\);
apply (13) at budget \(W/p_2\) to pay for
the \(\lesssim Q^\sigma\) second observations
at \(y,p_2\).

Use \(V_G,E_G\) for vertex and directed edge
counts. Count paths \(x\to z\to y\) with
distinct moving labels \(s,s',\ell,\ell'\).
The prescribed-label bound and (21) retain
at least a constant fraction of the minimum
degree at the continuation. Select a dyad
\([D,2D)\) of path counts per ordered
endpoint pair, retaining \(P_0\) paths. Then
\[
       V_G Q^{4m-2H_G}\lesssim E_G Q^{2m-H_G}
                 \lesssim P_0\le2D V_G^2,\qquad
                       Z=M^4/D\lesssim Q^{z_*}.                 \tag{24}
\]
In particular \(D\) exceeds one by a power.

At fixed endpoints each coprime product pair
\(U_1=s\ell,\ U_2=s'\ell'\) gives \(O(1)\)
paths. Indeed order the prime factors; two
middle lifts with the same ordering have
difference whose multiples by \(s',\ell\)
are within \(O(M/\mathcal A)\) of integers.
Thus they are within \(O(1/\mathcal A)\)
modulo one by coprimality, and (22) applies.
This works also if a factor repeats inside
a single product. Composition gives
\[
       U_1\alpha_x-U_2\alpha_y-J=O(M^2/\mathcal A),\qquad
           J=\ell j_{xz}+s'j_{zy}.
\]
As in [Z], (6.2)–(6.5), the triples have
rank at least two by coprimality and the
size of \(D\). Rank three would imply
\(D\ll M^6/\mathcal A\) by the full-rank
volume bound, impossible by \(z_*<2-t-m\).
Taking the primitive plane normal gives
\[
 \begin{split}
  &1\le q\ll Z,\quad(q,h_x,h_y)=1,\quad
        |q\alpha_i-h_i|\ll Z/\mathcal A\qquad(i=x,y),\\
  &U_1 h_x-U_2 h_y=qJ .
 \end{split}                                                       \tag{25}
\]
For the normal bounds project the saturated
plane lattice to coordinate pairs in the box
of radii \(O(M^2), O(M^2), O(M^2/\mathcal A)\);
each nonzero projection determinant is at
most a constant times the projected area
divided by \(D\), as in [T], (20). The last
identity holds for all paths of the selected
endpoints. Use one choice per endpoint pair.

If \((q,h_y)>1\), any prime dividing this
gcd divides \(U_1\), and has size comparable
to \(M\). At fixed \(x\) there are at most
\(\lesssim Q^{.6}\) denominators by (23),
each with \(O(1)\) such prime divisors.
Dividing at \(y\) by that prime allows
\(\lesssim (Z/M)Q^{-g'}\) choices of \(y\).
Put \(\Delta_i=\mathcal A(q\alpha_i-h_i)\),
\(W_i=q+|\Delta_i|\). Among the remaining
unit approximants, \(W_x\le\sqrt{\mathcal A}\)
allows \(O(1)\) at fixed \(x\) by volume in
rank two and primitivity in rank one. Use
(23) with budget \(O(Z)\) at \(y\).
Each loss, also with the endpoints reversed,
is negligible: multiplying by \(O(D)\) and
comparing with (24), the respective relative
exponents are bounded by
\[
        2H_G+.6-g'-m<0,\qquad 2H_G-g'<0
\]
by (6), (9), (10), (20). Thus a fixed fraction
of the selected paths survives.

### The last row count

By (25), coprimality and the unit restrictions,
every path prime is a unit modulo \(q\). At
the middle vertex put
\[
           h_z=\frac{s h_x-qj_{xz}}{s'}
                  =\frac{\ell'h_y+qj_{zy}}{\ell}.
\]
It is integral by \((s',\ell)=1\), and a unit
modulo \(q\). Equation (22) implies
\(s\Delta_x-s'\Delta_z=O(Mq)\)
and the corresponding second-edge relation.
Thus \(W_x\asymp W_z\asymp W_y\).
Group by a dyadic scale \(W\) of \(W_x\)
with \(\sqrt{\mathcal A}\ll W\ll Z\).
For fixed \(W,q\) form the row of all vertices
with unit numerators of comparable budget,
and edges satisfying the exact numerator
identity with unit labels. Take sufficiently
wide fixed comparison constants. Numerators
are unique as \(Z/\mathcal A=o(1)\).
Let \(n_q,E_q,P_q\) count row vertices,
directed row edges and the paths assigned
to this row by their endpoints, respectively.

The estimates of [A], (26), are
\[
      n_q\lesssim W Q^{-g'},\quad
      \sum_q E_q\ll E_G(1+W^2/(M\mathcal A)),\quad
      P_q\ll E_q\sqrt{n_q}\frac{M^4}{W\sqrt D}.                  \tag{26}
\]
The first is (23). The second counts the
possible \((q,h_x)\) at one edge using
\(s h_x\equiv qj_{xz}\bmod s'\).
In coordinates \((q,\Delta_x)\) this lattice
has covolume \(s'\mathcal A\); use volume or
primitivity on a line.

For the last use [Z], Lemma 6.1. We recall
the rotation check because \(m\) here varies.
Between any two row endpoints there are
\(O(L_*)\) paths with coprime products, where
\(L_*=M^4/W\gg D\). Compare with one such
path of products \(U_1^*,U_2^*\). The
determinant \(U_1U_2^*-U_1^*U_2\) is a
multiple of \(q\) by the row identities and
is \(O(M^4q/W)\) by eliminating a displacement
of size comparable to \(W\) when \(q\)
is small compared with \(W\); use the trivial
bound otherwise. Each determinant gives \(O(1)\)
product pairs by coprimality and the comparable
product sizes. Sharing a prime between the
two first products or the two second products
costs \(O(1+L_*/M)=o(D)\), since the determinant
is then divisible by that prime in addition to
\(q\), and
\[
        z_*-A_*/2-m\le-.1-t/8+w'/3<0 .
\]
For the number \(P(z)\) of assigned paths
through a middle vertex \(z\), pair each
with another path of the same endpoints
avoiding these primes. There are
\(\gg D P(z)\) pairs since all paths of
those endpoints are in the same row.
Rotate the two paths to give two paths
from \(z\) to the other middle vertex,
one through each endpoint. Both have coprime
products by the exclusions, and recover the
original paths, as in [A], Section 9. Thus
\(D P(z)\ll n_q L_*^2\). Take the geometric
mean with the squared outdegree bound on
\(P(z)\), then sum over \(z\), proving (26).

Sum (26) in \(q\) and divide by the lower
bound \(E_G Q^{2m-H_G}\) of (24). The ratio
is bounded up to subpowers by
\[
       Q^{H_G-g'/2}\sqrt{Z/W}
                   \left(1+\frac{W^2}{M\mathcal A}\right).
\]
Its two relative exponents are at most
\[
 \begin{split}
 H_G-g'/2+(z_*-A_*/2)/2&\le-1/20+3t/16<0,\\
 H_G-g'/2+2z_*-2-2m+t&<-5w'/2\le0 .
 \end{split}                                                       \tag{27}
\]
For the second use both strict inequalities
in (20) and \(d_0\ge-4w'/3\) in (10).
The \(t\) coefficients cancel:
\(1/4-10/8+1=0\). This is why the calculation
gives a sixteenth in (3). Both powers are
strictly favorable and there are only
logarithmically many budgets. This contradicts
(24), proving Proposition 2 and Theorem 1.

## 9. Inputs and distinctions

* [D] External primitive Dirichlet critical-line
  theorem, including conductor one, OpenAI family
  384, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  It enters through the local estimates of [T]
  and the comparison in [W], not a new rebuild.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and
  T. Yang, *A mean-square estimate for the
  binary Goldbach problem under Dirichlet GRH*,
  Hexagon 2612.01454v1, Theorem 1.1 and
  Sections 2–6. The project at commit
  af617a84fae60f3c40e6e54e99ffe2a9232678f4
  adds Z. Wang as fourth author. The underlying
  bilinear lattice method, prime extraction,
  incidence exchange, lift, path plane and
  rotation count are theirs. Section 1.1 there
  identifies the closed boundary of the final
  power inequalities at the whole-range
  exponent. For the convolution identity see
  D. R. Heath-Brown, Canadian Journal of
  Mathematics, 1982.
* [A] Note 81, *A power saving on sparse
  progressions for the binary Goldbach mean
  square*, SHA-256
  26364faa2d08a217eba3bfff87c5f836427296eada66dff92c4bc991ba6ed466,
  in particular Sections 5 and 7–9. That
  calculation used full occupancy in exponent
  and the exact critical level. Here the
  numbers of observations per retained cell
  can be smaller by a power, and both the
  heights and label scales can change.
* [W] Note 82r1, *Where an arbitrary short
  weight can affect the binary Goldbach mean
  square*, SHA-256
  9e8c7bed0353478de16786f7f7e5d813fef4996bb9d2ed9e1b121497b07ecd3d,
  particularly Sections 3–4 and 8–9. Its
  proof chooses one of the first two groups
  outside the arbitrary atom, so that a
  positive displacement \(d_0\) must be allowed.
* [T] Note 83, *Square-root dependence on
  progression length in the signed B22
  problem*, SHA-256
  f6d314fb4e4bdbe000b8f78537acf098c380b359b74bac3fb9463c3949350581,
  Sections 3–7. Here we use its collision
  argument beyond the cube-root scale in
  Section 4 by bounding the rank-two
  denominators separately. For the original
  B22 integrals at labels above the fourth
  root, [T], Theorem 1, already gives stronger
  length dependence than the new term of (3).

This is an analytic paper argument. Bounds
(1)–(2) are for the **sum** of squared errors
over a progression. For a subset one can use
the length of a containing progression; the
argument does not apply with the cardinality
of an arbitrary subset instead. There is no
claim of proportionality to the density,
a new record for the number of unrepresented
integers, or a pointwise Goldbach result.

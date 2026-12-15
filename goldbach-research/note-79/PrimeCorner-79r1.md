# A prime corner for the full B22 mean square

**Research note 79, revision 1.** 15 December 2026 UTC. AI-assisted paper draft.

At the exponent \(19/8\) in the complete signed
mean square, only one corner can be an obstruction.
Both short labels must be primes, as close in power
to \(n^{1/4}\) as we wish. We give the remaining
quantity as a four-prime discrepancy, with its local
factors. The comparison saves a fixed positive power,
without a numerical value for the saving. We do not
bound the remaining discrepancy below this exponent.
We use the external primitive Dirichlet critical-line
theorem [D].

The proof adapts the lattice and graph methods of
Zhou, Zou, Yang, Miao and Yang [Z]. An endpoint with
two consecutive prime dilations requires a joint
collision argument. The repeated-image deletion at a
single dilation in [Z] has no strict margin there.

## 1. Complete sums and the comparison

Use \(N\le n\le2N\) integral, \(L=1+\log N\),
\(e(t)=\exp(2\pi i t)\), and the circle of mass one.
Write \((a,b)\) for gcd, and \(\|t\|\) for distance
to an integer. Put
\[
 \begin{split}
 U_n&=\lfloor n^{1/16}\rfloor,\qquad Q_n=\lfloor n^{1/3}\rfloor,
       \qquad \gamma_n=256 Q_n\lfloor\log_2(n+2)\rfloor^2/n,\\
 D_n(a)&=\sqrt{U_n\lfloor n^{111/256}\rfloor/a},\qquad
 \alpha_n(a)=-\sum_{d\mid a,\ d\le U_n}\mu(d),\\
 R^0_{a,n}&=\Lambda,\qquad
 R^1_{a,n}=\mu_{>D_n(a)}*\Lambda_{>D_n(a)}*{\bf1}
 \end{split}
\]
using Dirichlet convolution with the indicated strict
cuts and constant function one. Let \(J_n\) be the
indicator outside all arcs of radii \(\gamma_n/q\)
at reduced fractions of denominator \(q\le Q_n\).
For \(i,j\in\{0,1\}\) define
\[
 \begin{split}
 T^i_{a,n}(x)&=\sum_{U_n<k\le n/a} R^i_{a,n}(k)e(akx),\\
 X_{ij}(n)&=\sum_{a,b}^{*}\alpha_n(a)\alpha_n(b)
          \int J_n(x)e(-nx)T^i_{a,n}(x)T^j_{b,n}(x)\,dx .
 \end{split}                                                       \tag{1}
\]
The star takes all ordered pairs
\(n^{1/4}<a,b\le Q_n,\ |\log(b/a)|>(1+\log n)^{3/50}\).
In particular all offsets of the two long frequencies
are included. In the notation of Note 78 these are
\(S,M,V\) according to \(i+j=0,1,2\), respectively.

Let \(0<\kappa\le1/12\) be fixed. Denote by a double
star the restriction of the star to **primes**
\(a,b\le n^{1/4+\kappa}\). Use the ordinary singular
series in the normalization
\[
 {\mathfrak S}(n)=\prod_{p\mid n}{p\over p-1}
              \prod_{p\nmid n}\left(1-{1\over(p-1)^2}\right)
\]
over primes, so it is zero for odd \(n\). Define
\[
 \begin{split}
 G_\kappa(n)=\sum_{a,b}^{**}\left[
       \sum_{\substack{ap+b\ell=n\\p,\ell>U_n\ {\rm prime}}}
               \log p\log\ell
 - {n\mathfrak S(n)\over ab}\,{\bf1}_{(ab,n)=1}
             {a-1\over a-2}{b-1\over b-2}\right].
 \end{split}                                                       \tag{2}
\]
One should not drop the short-prime local corrections
at the precision of this paper.

**Theorem.** With [D], for some \(\delta=\delta(\kappa)>0\),
\[
       \sum_{N\le n\le2N}|X_{ij}(n)-G_\kappa(n)|^2
                             \ll_\kappa N^{19/8-\delta}.           \tag{3}
\]
In particular, on even targets, a fixed power saving
over \(19/8\) for the full squared sum of **any one**
of (1) and (2) is equivalent to such a saving for
all of them, with possibly different savings. This
follows by the triangle inequality in the Euclidean
norm and holds also on all targets. No comparison
on the scale of the full contrast in Note 78 is
implied. We are not making a pointwise reduction
here.

## 2. The wave estimate needed

Put \(Q=\sqrt N\), reserving \(Q_n\) for (1). Define
\[
 \lambda_Y(x)=\min_{q\ge1}(q+Y\|qx\|),\qquad
 \mathfrak d=\{x:\lambda_N(x)\ge N^{1/3}/10\}.
\]
Write \(\lesssim\) for an upper bound up to
\(O_\epsilon(Q^\epsilon)\) for every \(\epsilon>0\).
In a contradiction along a sequence going to infinity
it means up to \(Q^{o(1)}\), with \(\gtrsim\) the
reverse. All length exponents in the proof of the
wave estimate are to base \(Q\).

Use dyads \(a\sim A,\ k\sim P\) (half-open, factor
two), \(N^{1/4}/2\le A\le2N^{1/3}\), \(AP\le2N\).
Let \(I,K,I_d\) be intervals, \(K\subset[1,2N]\),
and write \(P^+(a)\) for the largest prime factor
with \(P^+(1)=1\). Consider
\[
 \begin{split}
 F(x)&=\sum_{\substack{a\sim A,\ k\sim P\\ k\in I,\ ak\in K}}
                      u_a\Lambda(k)e(akx),\\
 u_a&={\bf1}_{P^+(a)\le 2A/\lfloor N^{1/16}\rfloor}
       a^{it}\sum_{\substack{d\mid a,\ d\in I_d\\
                          d\le U_{2N}}}\mu(d)d^{it'} .
 \end{split}                                                       \tag{4}
\]
The twists \(t,t'\) are real and arbitrary. The
smoothness restriction in (4) will be exact for the
composite part of (1), after summing the divisors.
We will show that for an absolute \(\epsilon_0>0\)
\[
                \int_{\mathfrak d}|F|^4\ll N^{19/8-\epsilon_0}.
                                                                    \tag{5}
\]
For general divisor-bounded \(u_a\), Note 64r1 [S],
(11), gives instead
\[
            \int_{\mathfrak d}|F|^4\lesssim N^{5/2} A^{-1/2}.
                                                                    \tag{6}
\]

We specify the local estimates used below. For the
first line of (4), with arbitrary \(|u_a|\lesssim1\),
\(AP\asymp Y\), \(P\ge A\), and for
\(x=h/s+\beta\), [S], (7), separates a main term
\(M\) and error \(E\), with
\[
 \begin{split}
 |M|&\lesssim Y/[q(1+Y|\beta|)],\qquad q=s/(s,h),\\
 \sum_{h\bmod s}\int_{-R_0}^{R_0}|E(h,\beta)|^2d\beta
                   &\lesssim A+s(1+YR_0),\\
 \sum_{h\bmod s}|E(h,\beta)|^2
                   &\lesssim Y\big(A+s(1+Y|\beta|)\big)
 \end{split}                                                       \tag{7}
\]
for \(0<R_0\le1,\ |\beta|\le1,\ s\le Y\).
Here \(Y\) is of fixed positive power size in \(Q\).
The proof there works without the lower restriction
on \(A\) in (4): the character mean square on the
short variable of length \(A/g,\ g=(a,s)\), costs
\(\lesssim (A/g+(s/g)T)A/g\) for \(T\ge1\);
the discarded powers dividing the modulus cost
\(\lesssim s A^2\) in the last line and
\(\lesssim R_0sA^2\) in the second, using \(A^2\le
AP\). These are the same estimates for smaller
\(A\). Length and coefficient factors \(Q^{o(1)}\)
are harmless, including summing a subpower number of
dyads and taking \(AP=Y Q^{o(1)}\) in this convention
(with the signed exponent in \(o(1)\) unrestricted).
The bounds in (7) for denominator \(s\le Y Q^{o(1)}\)
also follow from the same proof since all moduli
remain polynomially bounded. We use (7) with
untwisted long von Mangoldt coefficients.

Here are two consequences for \(1/Y\)-separated
observations at which the wave has modulus at least
\(H\), and all the main terms on the arcs used have
size \(o(H)\). If \(A\lesssim W,\ 1\le s\le W\lesssim Y\),
\[
 \#\{x:\|s x\|\le W/Y\}\lesssim YW/H^2,\qquad
 H^2\lesssim Y(A+\lambda_Y(x)).
                                                                    \tag{8}
\]
For the second take a minimizing reduced fraction in
(7). For the first enlarge each displacement interval
by \(1/Y\), and use local Sobolev on the wave
itself. Indeed the derivative divided by \(Y\)
has the same estimates by partial summation in
the physical frequency (the bound for the main
term holds also on each shorter prefix). Integration
over the disjoint small intervals at fixed \(h\)
gives (8). More explicitly, our uses have
\(Y/\lambda_Y(x)\le H Q^{-c}\) for a fixed \(c>0\);
this also holds up to fixed factors in a \(1/Y\)
neighborhood, by the triangle inequality. Thus every
prefix main term is harmless there. The bound remains
valid for spacing \(Q^{-o(1)}/Y\) and subpower
changes to the observation radii by the same proof,
or by taking separated subfamilies.

## 3. Consequences of saturation

Suppose (5) fails. Select a sequence attaining
\(\int_{\mathfrak d}|F|^4\gtrsim Q^{19/4}\).
By (6), \(A=Q^{1/2+o(1)}\). On a dyadic level
\(H\le |F|<2H\) retaining this size, take a maximal
\(1/N\)-separated subset \(\Theta\) and put \(R=|\Theta|\).
The number of relevant levels is logarithmic by
the trivial bound and discarding values below one.
Covering by the \(1/N\) neighborhoods and then the
additive large sieve give
\[
     RH^4/N\gtrsim Q^{19/4},\qquad RH^2\lesssim N AP.
\]
In particular \(H\gtrsim Q^{11/8}\). Pass to
subsequences for all limiting exponents and write
\[
 AP=Q^{2-c+o(1)},\qquad H=Q^{3/2-v+o(1)},\qquad
                          c\ge0,\quad v\le1/8 .
\]
We have \(P\ge A\) for large \(Q\) by the trivial
bound and \(H\gtrsim Q^{11/8}\).
At observations and on the small intervals in
(8) the main term is \(\lesssim N^{2/3}\) by the
definition of \(\mathfrak d\). Indeed one may
increase \(Y=AP\) to \(N\) up to constants in the
first line of (7), and this enlargement works
also in the two error upper bounds there. Thus we
use (8) with \(Y=N\) even before knowing \(c=0\).
In particular \(v\ge0\), by Dirichlet approximation,
and
\[
 \lambda_N(x)\gtrsim Q^{1-2v},\qquad
 \#\{x\in\Theta:\|s x\|\le W/N\}\lesssim W Q^{-1+2v}
              \quad(A\lesssim W,\ 1\le s\le W\lesssim N).
                                                                    \tag{9}
\]

Use the unit phases \(\rho_x=\overline{F(x)}/|F(x)|\).
A bilinear expression
\[
      G(x)=\sum_{s\asymp H_1,\ m\asymp H_2}
                            b_s b'_m e(smx),\qquad
                 |b_s|,|b'_m|\lesssim1,\quad H_1H_2\asymp AP,
\]
with \(H_1=Q^{p+o(1)}\), is called retained when
\(\left|\sum_{x\in\Theta}\rho_xG(x)\right|\gtrsim RH\).
For \(p<1+c-2v\), [Z], Lemma 3.2, gives
\[
 {RH^4\over N}\lesssim
   Q^{5-(p+c)/2}+Q^{5-p-c+2v}+Q^{4+4v-2c}.                       \tag{10}
\]
Here is the application, to specify the boundary
convention. We have \(c\le 1/4-2v\) from the two
large-sieve inequalities above. Cauchy in \(m\)
and a smooth dyadic majorant with compact frequency
support give
\[
   R^2H^2\lesssim H_2^2 K_0 R_2,\qquad
                       K_0\gtrsim\max(1,H^2/H_2^2),
\]
where \(R_2\) pairs \(x,x'\) contribute in a
fixed rank and dyadic count \(K_0\) of the lattice
\((s,t,sx-tx'-j)\) in a centered box with radii
constant multiples of \(H_1,H_1,1/H_2\). This is
[Z], (3.8)–(3.9), with integer \(s,t,j\).
Rank three contradicts \(H_1^2 H_2=o(H^2)\).
In rank one the perpendicular dual-plane argument
of that lemma gives
\[
     1\le z\ll Q U,\qquad \|zx\|,\|zx'\|\ll U/Q,
                   \qquad U=Q/\sqrt{H_2K_0}.
\]
In rank two use the normal obtained by a plane
basis cross product, with \(U=QH_1/(H_2K_0)\).
Both have \(U\lesssim Q^{1/3}\): in rank one
take the smaller of \(Q^{(p+c)/2}\) and
\(Q^{(1-p-c)/2+v}\), in rank two use
\(U\lesssim Q^{2v-c}\). For each \(x\), the
number of \(z\) is \(\lesssim U^2+Q^{2v}U\)
by the volume or line bounds on
\((z/Q,Q(zx-j))\) and (9). For each such \(z\)
there are \(\lesssim Q^{2v}U\) possibilities
for \(x'\), by (9) with \(W\) a constant multiple
of \(QU\); nonemptiness guarantees \(QU\gtrsim
Q^{1-2v}\gtrsim A\). Substitution gives (10)
as in [Z]. The argument requires no strict
inequality at \(v=1/8\).

Every product test on integers of polynomial size
can here be separated by truncated Perron inversion
at a half-integer. For clarity, for \(a_1,a_2\)
positive integers at most \(Q^{C_1}\), use
\[
 {\bf1}_{a_1\le a_2}={1\over2\pi}
     \int_{-Q^{C_2}}^{Q^{C_2}}
       \left({a_2+1/2\over a_1}\right)^{1/\log Q+it}
                    {dt\over 1/\log Q+it}
                      +O(Q^{-30})
\]
with \(C_2>C_1+32\), using the distance to zero
of the log ratio. Put a product being tested
against a fixed bound in the denominator, using
complements for lower tests. For comparisons of
two single coordinates there is no such constraint.
The cost in absolute mass is logarithmic; errors
remain negligible in all the pairings since there
are only constantly many tests and \(\lesssim Q^2\)
terms per observation. A fixed choice of all the
separate multipliers therefore retains the pairing,
with the subpower convention, if the unseparated
sum does. In particular separating \(ak\in K\)
at once gives (10) with \(p=1/2\). Thus \(c=0\),
since for \(c>0\) all three terms save a power.
Every retained separated product now has the
following forbidden open interval for **any**
subset of its atom exponents:
\[
                           (1/2,\ 1-2v).                          \tag{11}
\]
This follows by grouping that subset against its
complement in (10), using the divisor bound.
The same test applies to any refined product
that still retains the original pairing.

## 4. Forcing a prime or a pair of primes

We decompose the label **first**, without opening
\(\Lambda(k)\). Write \(a=d l\) in (4). In the
ordered prime factorization of \(l\), with
multiplicity, take the first prefix reaching
\(Q^{1/8}\) if there is one. Write that prefix
as \(jp\), where \(j<Q^{1/8}\), \(p\) is the
crossing prime, and repeat on the residual factor.
Keep the final residual below \(Q^{1/8}\). There
are boundedly many steps. The data are unique
also at repeated primes. The ordering conditions
are comparisons of the largest and smallest
prime factors of individual pieces, omitted at
units. The tests for the stopping rules, including
whether there is a next prefix, follow from
\(j<Q^{1/8}\le jp\) and the final residual bound.
The largest-prime restriction on the whole label
is imposed separately on each piece, including
\(d\).

Pass to dyads for these pieces, with a separate
unit case. Retain one box and fixed twists by
separating just the label tests as above, including
\(a\sim A\), not \(ak\in K\). There are only
logarithmically many choices per atom, and the
retained box may be chosen among those meeting
the exact restrictions, with length product
comparable to \(A\). The label atoms have total
exponent \(1/2\). All but the specified crossing
primes have exponents at most \(1/8\), and those
primes have exponents at most \(3/8\).
Throughout, the original coefficients of
\(\Lambda(k)\) are unchanged at this stage.

For the moment expand the long von Mangoldt
function by the Heath-Brown identity as in [Z],
Section 3.1:
\[
   \Lambda=\sum_{j=1}^{40}(-1)^{j-1}{40\choose j}
                \mu_0^{*j}*{\bf1}^{*(j-1)}*\log,\qquad
                        \mu_0=\mu_{\le Q^{1/16}},
\]
valid here since \(Q^{40/16}>2N\), and \(\log\)
is the arithmetic function. Retain one dyadic
box of the expansion with pairing \(\gtrsim RH\).
Before any new twists, no flat or logarithmic
variable can have exponent \(b>5/8\). Indeed,
fixing the product \(s\) of its companions, it
ranges over an interval. Partial summation and
the geometric bound cost in total at \(x\)
\[
        \lesssim\sum_{s\ll Q^{2-b+o(1)}}
                           \min(Q^{b+o(1)},1/\|sx\|).
\]
Choose \(\eta=\eta(Q)>0\) tending to zero slowly
enough that (9) gives \(\lambda_N(x)\ge Q^{1-2v-\eta}\)
uniformly. Dirichlet approximation up to
\(\lceil4Q^{1+2v+\eta}\rceil\), reducing the
fraction \(h/q\), gives \(N\|qx\|\le Q^{1-2v-\eta}/4\).
Thus \(q\gtrsim Q^{1-2v}\) and
\(q\lesssim Q^{1+2v}\lesssim Q^{5/4}\).
The ordinary
block estimate is
\(\lesssim Q^2/q+Q^{2-b}+q+Q^b\), sufficient for
\(5/8<b<11/8\). To see it, in blocks of length
a small constant times \(q\) the residues are
separated at scale \(1/q\); keep the nearest
one trivially. For \(b\ge11/8\) all the \(s\)
are below \(q\) by a power, and the distance
from zero is also \(\gg1/q\), giving
\(\lesssim q\). This contradicts retention.
Now separate the tests on \(k\) and \(ak\).
By (11) each long atom has exponent at most
\(1/2\).

Start with the entire label as a single group
of exponent \(1/2\), keeping the label atoms
available for subsequent tests of (11). Merge
long groups as long as their combined exponent
is at most \(1/2\). The long groups sum to
\(3/2\), and any two remaining ones sum to at
least \(1-2v\ge3/4\) by (11). There are exactly
three or four.

* With four long groups all have exponent \(3/8\)
  and \(v=1/8\), by averaging. A proper split
  of one such group into two positive parts is
  impossible: one part would be below \(1/4\)
  and could be added to the whole label in (11).
  Thus a group has a flat or logarithmic atom
  of exponent \(3/8\). Return to the retained
  Heath-Brown box before the tests on \(k,ak\)
  were separated and split this atom at the
  first prefix reaching \(Q^{1/8}\), as in [Z],
  Section 4.1. Keep the dyad on the old atom,
  the order and the new stopping test until
  separation. Some such refined, separated box
  retains the pairing. Its initial product and
  residual have exponents at most \(1/8,1/4\),
  respectively, so the same no-split argument
  forces a **prime of exponent \(3/8\)**.
* With three long groups all have exponent
  \(1/2\). Any positive label atom must have
  exponent at least \(1/2-2v\ge1/4\) by adding
  it to a long group in (11). Since no label
  atom exceeds \(3/8\), it follows that
  \(v=1/8\) and there are **two label primes of
  exponent \(1/4\)**; the other label atoms
  have total exponent zero.

In particular \(R=Q^{5/4+o(1)}\), \(H=Q^{11/8+o(1)}\).
After deleting a negligible part of the retained
pairing we can require
\[
                             \lambda_N(x)=Q^{1+o(1)}.             \tag{12}
\]
In fact for fixed small \(\eta>0\) the number of
observations with \(\lambda_N(x)\le Q^{1-\eta}\)
is \(\lesssim Q^{5/4-2\eta}\), by summing (9)
over the possible denominators. Cauchy and the
additive large sieve for the retained product
of length \(\ll N\) give a power saving on these
observations. One may let \(\eta\) tend to zero
sufficiently slowly. The same reasoning applies
to a retained sum with the product cut still
in place.

In the three-group case return to the retained
label box **before** expanding \(\Lambda(k)\).
The pairing still retains size \(\gtrsim RH\).
We can replace \(ak\in K\) by separated interval
tests without putting a twist on \(k\). Indeed
subdivide the possible labels into \(O(D)\)
intervals of length \(O(A/D)\), for \(D=Q^{o(1)}\)
tending to infinity. On each freeze the label at a
representative for the test on \(k\). The combined
error is supported on \(O(1+N/D)\) frequencies
within \(O(N/D)\) of the endpoints of \(K\);
coefficients are divisor bounded. Its pairing
costs \(\lesssim RH/\sqrt D\) by the large sieve,
since \(RH^2=Q^{4+o(1)}\). Take \(D\) subpower
but large enough to make this negligible: the
subpower loss before \(1/\sqrt D\) is independent
of \(D\). Select one interval and separate its
label test. We have two possible conclusions,
with all scalar coefficients \(\lesssim1\):
\[
 \begin{split}
 RH&\lesssim\sum_{x\in\Theta}\sum_{p\sim M}|C(px)|,\qquad
                 M=Q^{a+o(1)},\quad p\ {\rm prime},\\
 a&=3/8:\quad C(y)=\sum_{m\ll N/M} b_m e(my);\\
 a&=1/4:\quad C(y)=\sum_{p'\sim M'} b_{p'} C_2(p'y),\qquad
           M'=Q^{1/4+o(1)},\quad p'\ {\rm prime},\\
 &\hspace{37mm}C_2(z)=\sum_{r\lesssim1} d_r
                    \sum_{k\sim P,\ k\in I'}\Lambda(k)e(rkz).
 \end{split}                                                       \tag{13}
\]
Here \(I'\) is an interval. The notation \(r\lesssim1\)
means a range \(1\le r\le Q^{o(1)}\). In both
cases \(C\) has frequencies \(\ll N/M\) and
coefficients \(\lesssim1\). In the last case
\(C,C_2\) satisfy (7) at lengths of exponents
\(7/4,3/2\) and short-label exponents \(1/4,0\),
respectively. This is why we returned to the
unexpanded long variable.

## 5. A graph test at full incidence

We give details of the graph argument in the
regime needed here. The exchange of labels and
the lift are from [Z], Section 5. We will use
paths of either two or three edges; in this
regime one can finish by counting the endpoints.

Use \(Y=Q^{b+o(1)},\ M=Q^{a+o(1)},\ B=Y/M\).
The observations \(\Omega\) are separated at
scale \(1/Y\), have cardinality \(Q^{\nu+o(1)}\),
and satisfy
\[
 \begin{split}
       \lambda_Y(x)&\gtrsim Q^{b/2},\\
 \#\{x\in\Omega:\|q x\|\lesssim W/Y\}
                       &\lesssim W Q^{-g},\quad g=b-\nu,\quad
              1\le q\lesssim W,\quad Q^{b/2}\lesssim W\lesssim Q^\nu .
 \end{split}                                                       \tag{14}
\]
As usual we allow subpower factors also in the
spacing, and in (14) allow any specified subpower
enlargement. Use the following triples and path
lengths:
\[
 \begin{array}{c|c|c|c}
 b&a&\nu&l\\ \hline
  2&3/8&5/4&2\\
  2&1/4&5/4&3\\
  7/4&1/4&5/4-2\sigma,\quad 0<\sigma\le3/16&3
 \end{array}                                                       \tag{15}
\]
Suppose there are \(\gtrsim Q^\nu M\) incidences
\((x,p)\) with \(x\in\Omega,\ p\sim M\) prime,
such that \(px\) lies in a set of
\(\lesssim Q^\nu\) cells in the partition of
the circle into \(\lceil B\rceil\) equal half-open
intervals. We show this is impossible.

Write \(y_p(x)\) for the cell center and \(n_{y,p}\)
for the number at a fixed center and label.
For any subset \(\Omega'\) and any retained
incidences over it,
\[
                \sum_{y,p} n_{y,p}^2\lesssim M|\Omega'|.          \tag{16}
\]
Indeed two observations at the same center and
prime satisfy \(\|p(x-x')\|\le1/B\). Use the
nonnegative kernel \(J^{-2}|\sum_{k=1}^J e(kt)|^2\)
with \(J=\lfloor B/8\rfloor\), bounded below
there at \(t=p(x-x')\). Its zero frequency
costs \(O(M|\Omega'|^2/B)\); the rest costs
\(\lesssim Y|\Omega'|/B\) by the dual large
sieve since \(kp\ll Y\) has subpower multiplicity.
Here \(\nu<b-a\). Thus we can keep
\(\gtrsim Q^\nu M\) incidences with
\(n_{y,p}\lesssim1\), discarding those with
multiplicity above twice the second moment
divided by the count.

Count triples \((p,x,s)\) with both incidences
retained and \(p\ne s\). There are
\(\gtrsim Q^\nu M^2\) by Cauchy. Pair triples
within each \((p,y_s(x))\) to obtain
\(\gtrsim Q^\nu M^3\) ordered pairs. The pairs
with equal last prime cost \(\lesssim Q^\nu M^2\)
by the multiplicity bound just obtained. For the
others write the observations as \(x,x'\), last
primes as \(s,t\), and
\[
                  E=(y_p(x),y_p(x'),s,t)=(y,y',s,t).
\]
For fixed \(p,E\) the multiplicity is \(\lesssim1\).
Also \(\|s y-t y'\|\ll M/B\) by
\(y_s(x)=y_t(x')\). A second application of the
kernel, now with \(J\) a small constant times
\(B/M\), bounds the number of possible \(E\) by
\[
           \lesssim M^2 Q^{2\nu}/J+ M B Q^\nu/J
                      \lesssim Q^\nu M^2.                          \tag{17}
\]
For the nonzero frequencies use Cauchy over
\(s\) and the large sieve on the centers at
frequencies \(ks\ll B\) as in (16); the first
term fits since \(\nu+2a\le b\). Pairing at
fixed \(E\) therefore gives \(\gtrsim Q^\nu M^4\)
ordered pairs of records with distinct common
primes \(p,p'\); equality would cost only
\(\lesssim Q^\nu M^3\).

Fixing the distinct \(s,t\), now called \(p_1,p_2\),
gives a graph on the observation pairs
\((x_1,x_2)\) sharing a center at \(p_1,p_2\).
The new pairing gives an edge to \((z_1,z_2)\)
with labels \(s',t'\) (the former \(p,p'\))
if \(y_{s'}(x_i)=y_{t'}(z_i)\) at both coordinates.
Each record pair is recovered from the two
vertices and ordered labels. The graph has at
most \(Q^{\nu+o(1)}\) vertices. Some choice of
\(p_1,p_2\) gives average outdegree \(\gtrsim M^2\).
The reverse edges are present with labels swapped.
Deleting vertices below one quarter the original
average degree leaves a nonempty graph of minimum
outdegree \(\gtrsim M^2\). Prescribing one label
at a given vertex leaves \(\lesssim M\) edges
by \(n_{y,p}\lesssim1\).

Put \(\mathcal A=Bp_1p_2\asymp YM\).
For a vertex \(x\) with shared center \(y\), set
\(\xi_x=(y+K_x)/(p_1p_2)\), where \(K_x\) is
specified modulo \(p_1p_2\) by the nearest integer
to \(p_i x_i-y\) modulo \(p_i\). Then
\[
 \|x_i-(p_1p_2/p_i)\xi_x\|\ll1/Y,\qquad
          \|s'\xi_x-t'\xi_z\|\ll M/\mathcal A                     \tag{18}
\]
on every edge. For the second, both multiples
by \(p_1,p_2\) have distance \(\ll1/B\) to
integers. Cross multiplication of those integers
gives exact equality as \(M/B=o(1)\), and the
primes are coprime. Any arc of length
\(O(1/\mathcal A)\) contains \(\lesssim1\) lifts
by projection to the observations. Also
\(\lambda_{\mathcal A}(\xi_x)\gtrsim Q^{b/2}\)
by the first projection.

For each initial vertex take paths of length
\(l\) with all \(2l\) edge labels distinct;
there are \(\gtrsim M^{2l}\) paths. Multiplication
of the first labels and the second labels gives
coprime products \(U,V\asymp M^l\), and endpoints
\(x,z\) satisfy
\[
               \|U\xi_x-V\xi_z\|\ll M^l/\mathcal A.              \tag{19}
\]
Given the endpoints and products there are
\(\lesssim1\) paths. Indeed fix the ordering of
the primes. For a difference \(h\) of two possible
lifts at step \(i\), multiply by the product of
the first \(i\) second labels, and separately by
the product of the final \(l-i\) first labels.
The distances to integers are respectively
\(O(M^i/\mathcal A),O(M^{l-i}/\mathcal A)\).
Cross multiplication is exact since
\(M^l/\mathcal A=o(1)\); coprimality gives
\(\|h\|\ll1/\mathcal A\). Use the arc bound
at each intermediate step.

Fix \(x\) and a dyadic multiplicity \(D\) of
paths to \(z\) retaining \(\gtrsim M^{2l}\)
paths. Put \(Z=M^{2l}/D\lesssim Q^\nu\).
In every row of (15),
\[
  2la>\nu,\qquad \nu+(l-1)a<b,\qquad
             \max(2\nu-b-a,\nu-b/2)<g .                           \tag{20}
\]
The middle and last inequalities in the last
row use \(\sigma>0\). In particular \(D\)
grows by a power and there are \(\gtrsim D\)
distinct positive coprime pairs in (19). Their
triples \((U,V,U\xi_x-V\xi_z-j)\), with \(j\)
the nearest integer to \(U\xi_x-V\xi_z\),
span a plane. Indeed their first two coordinates
span two dimensions by coprimality, and rank
three would give \(D\lesssim M^{3l}/\mathcal A\)
by the volume bound, contrary to (20).
Thus, exactly as for [Z], (6.5), the three
projected covolumes of the saturated plane
lattice give an integer
\[
       1\le q\lesssim Z,\qquad
       \|q\xi_x\|,\|q\xi_z\|\lesssim Z/\mathcal A.                 \tag{21}
\]
To see this, take a basis of that lattice and
write its coordinate columns as \(u,v,w\) with
\(w=\xi_xu-\xi_zv-j\). The determinant of \(u,v\)
can be taken positive and equals \(q\); the
other two determinants give signed \(q\xi_x,q\xi_z\)
modulo integers. Each nonzero determinant is
bounded by a constant times the projected box
area divided by the number of distinct points,
since projection is injective there and the points
span the plane.

Now \(Z\gtrsim Q^{b/2}\). At fixed \(x\) there are
\(\lesssim Z^2/\mathcal A+ZQ^{-b/2}\) possible
\(q\), by the volume and line bounds for
\((q,\mathcal A(q\xi_x-j))\). Each \(q\) leaves
\(\lesssim ZQ^{-g}\) terminal vertices by (14)
on the first coordinate, using (18), since that
observation determines the shared center and there
are \(\lesssim1\) choices at the second prime.
The resulting path bound is
\[
      \lesssim M^{2l}Q^{-g}
                  \left(Q^{2\nu-b-a}+Q^{\nu-b/2}\right),
\]
contradicting (20). This proves the graph test.

## 6. Sampling and the two endpoint cases

We use an elementary selection with length
\(Y=Q^{b+o(1)}\), cardinality \(R_*=Q^{\nu+o(1)}\)
and separation at scale \(1/Y\). Suppose, for
primes \(p\sim M=Q^{a+o(1)}\), the sum of
\(|C(px)|\) over the observations and \(p\)
is \(\gtrsim R_* H_*\), with
\(R_* H_*^2=Q^{2b+o(1)}\). Here \(C\) has
frequencies \(\ll B=Y/M\) up to subpower factors,
coefficients \(\lesssim1\), and \(H_*/M\) grows
by a power. Suppose \(\nu<b-a\).

Select a dyadic value \(F_1=H_* Q^{\sigma+o(1)}/M\)
and all the incidences on this level giving
\(\gtrsim R_*H_*\) in total, with \(\sigma\ge0\).
Write \(\mathcal Y\) for their occupied cells at
resolution \(1/B\), as in Section 5. Then
\[
  I\gtrsim Q^{\nu+a-\sigma},\qquad
           |\mathcal Y|\lesssim B^2/F_1^2
                     \lesssim Q^{\nu-2\sigma}.                   \tag{22}
\]
The second inequality follows by sampling at one
point per cell, coloring into separated families
and applying the large sieve. It follows from
(16) and Cauchy that both counts in (22) have
the indicated exponents. We can keep this
incidence exponent with all of the following
properties:
\[
 \begin{split}
 n_{y,p}&\lesssim Q^\sigma,\qquad
        \#\{p:(x,p)\ {\rm retained}\}\lesssim Q^{a-\sigma},\\
 \#\{(x,p):y_p(x)=y\}&=Q^{a+\sigma+o(1)}
                               \quad(y\in\mathcal Y).
 \end{split}                                                       \tag{23}
\]
For the first, truncate by (16). For the second,
(16) for an arbitrary subset of size \(T\)
bounds its incidences by \(\lesssim M\sqrt{T|\mathcal Y|}\).
Thus observations of degree at least
\(Q^{a-\sigma+\eta}\) cost a power for every
fixed \(\eta>0\). Finally discard cells below
a small fraction of the average degree, using
the first bound for the upper estimate. All
these truncations can be made together, taking
the exponent slack to zero slowly. The same
conclusion holds if we additionally discard
incidences of strictly smaller exponent, before
the final cell truncation.

Apply this with \(\Omega=\Theta\), \(Y=N\),
\(\nu=5/4,\ H_*=H\), in (13). When
\(\sigma=0\) the first or second row of (15)
gives a contradiction, using (9), (12).
We therefore consider \(\sigma>0\).

**The dilation \(a=3/8\).** We include the
strict-margin argument of [Z], Section 4.2,
for comparison. For **both** cases of (13) choose
\(\eta=\eta(Q)>0\) tending to zero sufficiently
slowly that \(\lambda_N(x)\ge Q^{1-\eta}\)
uniformly by (12). At each observation take a
Dirichlet approximant up to \(\lceil4Q^{1+\eta}\rceil\)
and reduce to \(c/q\). Then \(N\|qx\|\le Q^{1-\eta}/4\),
so \(3Q^{1-\eta}/4\le q\le\lceil4Q^{1+\eta}\rceil\).
In particular \(q=Q^{1+o(1)},\ \|x-c/q\|\ll1/N\).
There are \(O(1)\) observations per fraction and
\(\lesssim Q^{1/4}\) per denominator by (9) with
\(W=\lceil4Q^{1+\eta}\rceil\). Distinct fractions
have spacing at least \(Q^{-2-o(1)}\).

The contribution from \(p\mid q\) to the
first line of (13) has square
\[
       \lesssim R M Q^{1/4} B^2=o((RH)^2).
\]
Indeed there are \(O(R)\) such pairs, sampled
near reduced fractions of denominator
\(\lesssim Q/M\) with multiplicity
\(\lesssim M Q^{1/4}\) per fraction. The sum of
squared suprema of \(C\) within distance
\(Q^{o(1)}/B\) of these fractions is
\(\lesssim (B+(Q/M)^2)B\lesssim B^2\).
This is the additive large sieve applied to
maximizing points, with a subpower enlargement
and coloring when necessary. For the remaining
pairs, let \(d_{q,j}\) count the distinct \((c,p)\)
with \(pc\equiv j\bmod q\). For fixed distinct
\(c,c'\) there is at most one reduced prime
pair giving equality: two choices have a
determinant divisible by \(q\) of size \(O(M^2)=o(q)\).
Thus \(\sum_{d_{q,j}\ge2}d_{q,j}^2\lesssim Q^{3/2}\).
For clarity about closer grids, over all distinct
reduced fractions of denominator \(\lesssim Q\) the sum
of squared suprema in the same neighborhoods costs
\(\lesssim (B+Q^2)B\): a \(1/B\) interval contains
\(\lesssim1+Q^2/B\) maximizing points by the
original grid spacing. The contribution from
repeated images therefore has square
\(\lesssim Q^{3/2} Q^2 B=o((RH)^2)\).
On the remaining incidences the sum of squares
is \(\lesssim Q^2 B\), so Cauchy, or division
by \(F_1\) on the selected level, forces
\(\sigma=0\). This eliminates this case.

**The dilation \(a=1/4\).** We use both primes
in (13). Fix the same Dirichlet fractions \(c/q\)
for the initial observations as above. For either
prime dyad, over **all** \((x,p)\) with \(p\nmid q\)
let \(d_{q,j}\) now count these pairs with
\(pc\equiv j\bmod q\), including the observations
themselves. The distinct-numerator argument just
given and the diagonal terms give
\[
                     \sum_{q,j} d_{q,j}^2\lesssim Q^{3/2}.         \tag{24}
\]
We first make deductions at the occupied cells
in (22), before any extra truncations. Choose a
representative \(y=px\) from each such cell.
As \(\lambda_N(x)\lesssim M\lambda_B(y)\),
\(\lambda_B(y)\gtrsim Q^{3/4}\). All the main
terms in (7) for \(C\) are \(\lesssim Q\),
strictly smaller than \(F_1=Q^{9/8+\sigma+o(1)}\).
Here and below this statement concerns reduced
approximants evaluated with their actual signed
displacement, or any of the arcs used in (8).
By (8) and Dirichlet approximation
\(F_1\lesssim Q^{21/16}\), so
\[
                            0<\sigma\le3/16 .                     \tag{25}
\]
In particular incidences with \(p\mid q\), at
most \(O(R)\), have strictly smaller exponent
than \(I\). Discard them. By (24) we can also
insist on
\[
                  d_{q,pc\bmod q}\lesssim Q^\sigma               \tag{26}
\]
on this first dyad, retaining the full exponent
in (22)–(23). Indeed those above
\(Q^{\sigma+\eta}\) cost a power for fixed
\(\eta>0\). Use representatives from the
remaining samples, and retain a separated color
of the cells. In the sequel the letter \(y\)
denotes the chosen sample, not necessarily
the center.

At this second observation set the size has
exponent \(\nu'=5/4-2\sigma\) and length
\(B=Q^{7/4+o(1)}\). Estimate (8) gives the
second line of (14) with
\(g'=7/4-\nu'=1/2+2\sigma\).
As for (12), remove cells of height
\(\lambda_B(y)<Q^{7/8-\eta}\), costing at most
\(Q^{\nu'-2\eta+o(1)}\) cells by summing (8)
over the denominators. Taking \(\eta\) tending
to zero sufficiently slowly gives both parts
of (14). At every such \(y\),
\[
                    \sum_{p'\sim M'}|C_2(p'y)|\gtrsim F_1 .
\]
Apply (22) again, this time with level parameter
\(\tau\) in place of \(\sigma\): the terminal
value is
\[
         F_2=Q^{7/8+\sigma+\tau+o(1)},\qquad \tau\ge0.
\]
If \(\tau=0\), the last row of (15) is a
contradiction. Thus \(\tau>0\). Moreover
\(\lambda_{B/M'}(p'y)\gtrsim Q^{5/8}\)
since \(\lambda_B(y)\gtrsim Q^{7/8}\).
By (7) at a minimizing fraction for \(C_2\),
\(F_2\lesssim Q^{9/8}\); its main term there
is \(\lesssim Q^{7/8}\). Consequently
\[
             0<\tau\le1/4-\sigma<1/4 .                           \tag{27}
\]
The two strict positivities will be used
separately.

## 7. The joint collision

Every retained second incidence \((y,p')\)
lifts through **all** the retained first
incidences in its cell. By (22)–(23) we have
at least \(Q^{7/4-\sigma-\tau-o(1)}\) triples
\((x,p,p')\). We discard \(p'=p\) and \(p'\mid q\),
costing \(O(1)\) per first incidence and thus
a smaller exponent by (27). We can also impose
\[
                  d'_{q,p'c\bmod q}\lesssim Q^\tau               \tag{28}
\]
where \(d'\) is (24) for the second prime dyad,
still **on the original observations**. Indeed
\(d'>Q^{\tau+\eta}\) gives
\(\lesssim Q^{3/2-\tau-\eta}\) pairs \((x,p')\)
and each has at most \(Q^{1/4-\sigma+o(1)}\)
choices of \(p\) by (23). This is the use of
the subset form of (16).

Map each triple to the reduced fraction
\[
                       {j\over q},\qquad j=pp'c\bmod q .
\]
It is within \(Q^{-3/2+o(1)}\) of a terminal
cell center: multiply the original error by
\(pp'\) and the first cell error by \(p'\),
then include the second cell error. By (22)
there are at most \(Q^{5/4-2\sigma-2\tau+o(1)}\)
terminal cells, and each such neighborhood
contains at most \(Q^{1/2+o(1)}\) distinct
fractions, by spacing at denominators \(\lesssim Q\).
Thus the number \(J\) of retained triples and
the sum of the squares of the fiber sizes satisfy
\[
 \begin{split}
       J&\gtrsim Q^{7/4-\sigma-\tau},\\
       \sum_{q,j} m_{q,j}^2
          &\gtrsim J Q^{\sigma+\tau}\gtrsim Q^{7/4}.
 \end{split}                                                       \tag{29}
\]
In a fiber, prescribing \(p'\) leaves
\(\lesssim Q^\sigma\) triples by (26), since
\(p'\) is a unit modulo \(q\). Prescribing \(p\)
leaves \(\lesssim Q^\tau\) by (28). Hence pairs
sharing any prime, even in opposite positions,
cost only \(\lesssim J(Q^\sigma+Q^\tau)\),
negligible by (25), (27).

For the rest, fix \(q\) and the two observed
numerators \(c_1,c_2\). The products \(u,v\)
of the two prime pairs are coprime,
\(\lesssim Q^{1/2}\), and satisfy
\(u c_1\equiv v c_2\bmod q\). There are
\(\lesssim1\) possible pairs of products. Indeed
this plane lattice has determinant \(q=Q^{1+o(1)}\).
If the points span the plane, volume suffices;
on a line there is at most one positive coprime
pair. Each product has at most two orderings,
and each observed numerator subpower multiplicity.
There are only \(\lesssim Q^{3/2}\) choices
of \(q,c_1,c_2\), by (9), (12). This contradicts
(29). We have proved (5): failure of every
fixed saving would have furnished precisely the
sequence just excluded.

## 8. Transfer to the original cuts

Write \(X_{00}^{**}\) for (1) with the two
prime-label and upper label restrictions in (2).
We first prove
\[
   \sum_{N\le n\le2N}|X_{ij}(n)-X_{00}^{**}(n)|^2
                       \ll_\kappa N^{19/8-\delta_1}               \tag{30}
\]
for some \(\delta_1>0\).

We detail the use of [S] to keep the factorization
in (4). For any two fixed waves \(F,F'\) of its
types (5), (19), write \(F_{\le n},F'_{\le n}\)
for the physical frequency prefixes; all initial
frequencies lie in \([1,2N]\). The proof of [S],
(23)–(25), gives
\[
 \begin{split}
  &\sum_{N\le n\le2N}
     \left|\int J_n F_{\le n} F'_{\le n} e(-nx)\,dx\right|^2\\
  &\hspace{8mm}\lesssim
       N^{7/3}+
        \left(\int_{\mathfrak d}|F|^4
                          \int_{\mathfrak d}|F'|^4\right)^{1/2}.
 \end{split}                                                       \tag{31}
\]
Indeed for the two full waves the masks are
binary sums of disjoint indicators in \(\mathfrak d\)
at fixed levels, so Bessel and Cauchy give the
second term. For a single tail on the first
wave, project the second masked wave to the
negative frequencies from \(-2N\) to \(-1\).
On \(\mathfrak d\) the vector projection bound
in [S], (24), gives the same product by Cauchy.
The part outside \(\mathfrak d\) costs only
\(\lesssim N^{7/3}\) by the local bound [S], (22),
and the near-rational estimate [S], (21).
For the two upper tails the physical offset
is at least \(N\); [S], (25), with the moving
endpoints and the short-block alternative
there, costs \(\lesssim N^{7/3}\) without using
the improved fourth moment. Thus the improvement
is needed only on the fixed full waves.

For \(X_{ij}-X_{00}\) use the identity
\[
 R^1_{a,n}=\Lambda-\Lambda_{\le D_n(a)}
     -\mu_{\le D_n(a)}*\log
     +\mu_{\le D_n(a)}*\Lambda_{\le D_n(a)}*{\bf1}.
\]
Each surviving term has on at least one side
a short polynomial or a free progression of
[S], (19), as in its Section 6: the modulus
\(a r s\) with \(r,s\le D_n(a)\), or \(ar\)
with just one such factor, is at most
\(U_{2N}\lfloor(2N)^{111/256}\rfloor\).
Keep that cap before separating the tests.
As there, the individual cuts are comparisons
of \(ar^2,as^2\) with the target-dependent
bound, and corrections for \(k\le U_n\)
have physical frequency \(\ll N^{1/3+1/16}\).
Comparisons cost logarithmic mass in separated
bounded multipliers, by the binary ranking
argument in [S] or Perron on integer products.
Thus (31) uses one fourth moment
\(\lesssim N^{7/3}\) by [S], (20), the other
\(\lesssim N^{19/8}\) by (6) or [S], (20).
Since \(7/3<19/8\), this saves a fixed power.

For \(X_{00}-X_{00}^{**}\), partition each side
into composites, primes above \(n^{1/4+\kappa}\),
and the remaining primes within the original
range. At least one of the first two descriptions
occurs. For the large-prime description we may
keep only dyads \(2A>N^{1/4+\kappa}\), obtaining
a fixed saving in (6). On a composite dyad
we may impose exactly the \(P^+\) test of (4)
and drop the test of compositeness. Indeed
a prime in the dyad fails that \(P^+\) test
for large \(N\). If \(a\) is composite and
fails it, then \(a=p r\) with
\(p>2A/\lfloor N^{1/16}\rfloor>U_{2N}\),
\(1<r<\lfloor N^{1/16}\rfloor\).
The divisors up to \(U_n\) give the complete
Möbius sum on \(r\), which vanishes. This
argument is made **before** separating the
moving tests.

Use \(\alpha_n(a)=-1\) at prime labels.
For the composites retain the divisor \(d\)
separately. The moving conditions on \(a,b,d\)
and the other short divisor, and the two
separated ratio gates, can all be imposed in
the log coordinates by common Fourier integrals
with total absolute mass a power of \(L\).
Indeed on the finite set of possible entries
the distinct log labels, log divisors or
log ratios have spacing at least \(N^{-C}\)
for a fixed \(C\). Move each endpoint between
successive entries respecting the exact tie
decision, and convolve the resulting interval
indicator, clipped beyond the possible range,
with a smooth unit-mass bump of radius below
one quarter the minimum spacing. The transforms
are bounded uniformly in \(n\) by
\(O(\min(L,1/|t|)(1+N^{-C'}|t|)^{-2})\)
for some fixed \(C'\). Use their envelopes
as common integration measures, keeping the
remaining bounded factors on the target side.
In particular the inner coefficients on a
composite dyad are exactly of the form (4)
up to sign. No arbitrary random signs on joint
label and divisor data are used for this step.

As in [S] first omit \(k>U_n\) and then subtract
the short correction, retaining its small
frequency cap before separating this last test.
This correction alone can use arbitrary bounded
multipliers on its individual coefficients;
it has the better fourth moment just used.
On every surviving pair of full waves (31)
now uses (5) or the improved (6) on at least
one side. Minkowski over the separated tests
and logarithmically many dyads proves (30).

## 9. The physical prime discrepancy

In [A] (Note 69) use its \(P,T,B,M,J^\infty\)
notation in this section only. We claim
\[
            \sum_{N\le n\le2N}
              |X_{00}^{**}(n)-G_\kappa(n)|^2
                                    \lesssim N^{7/3}.              \tag{32}
\]
Here is why its structured comparison [A], (8),
applies. Take one half-open dyad for each label.
In a class with \((a,n)=1\), the occupancy of
the prime interval \([A,2A)\) is exactly
primality of \(a\sim A\): a prime factor in
that interval cannot have a cofactor exceeding
one. The primes are larger than the minimum
required for the occupancy tests. In a class
with \((a,n)=d>1\), keep only prime \(d\)
and use the label equality \(a=d\) in the box.
Use the corresponding tests on \(b\). These
are class-specific choices with **zero** divisor
sums in the product of [A], i.e. the empty product
one. Label, upper-cut and ratio intervals are
allowed log boxes, with the separated condition
a union of two. Thus (8) of [A] gives a squared
cost \(\lesssim N^2\) for the total of
\(P-T-B-M\), summing all classes and then all
dyads. The total \(M\) costs
\(\lesssim N^{2/3}\) pointwise by [A]; here one
can also use (7) of [A] for distinct primes
and the ordinary square-root prime estimate
from [D].

For the remaining \(B\), [A], (5), gives a
pointwise cost \(\lesssim N^{2/3}\) to replace
it by \((n-1)J^0\) on these lists. Completion
to \(nJ^\infty\) costs the same: with
\(K_{a,q}=\mu(q/(q,a))/(a\varphi(q/(q,a)))\)
the sum over all labels of \(|K_{a,q}|\)
is \(O_\epsilon(N^\epsilon q^{-1+\epsilon})\)
by divisors of \(q\). Thus the tail costs
\[
 \ll_\epsilon N^{1+2\epsilon}
        \sum_{q>Q_n}(q,n)q^{-2+2\epsilon}\lesssim N^{2/3},
\]
taking arbitrarily small \(\epsilon\), by summing
over divisors of \(n\). Changing \(n-1\) to \(n\)
costs only a subpower factor in absolute size.
Finally the two primes are distinct by separation.
Formula (7) of [A] gives zero unless \((ab,n)=1\);
otherwise at each of \(a,b\) the ratio of the
new local factor to the usual one is
\((a-1)/(a-2)\) or \((b-1)/(b-2)\).
For odd \(n\) the factor at two vanishes.
This is precisely (2), proving (32).
Together with (30) it proves the theorem.

## 10. Inputs and distinctions

* [D] is the external primitive Dirichlet
  critical-line theorem including conductor
  one, OpenAI family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1.
  We cite this input without a local rebuild.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and
  T. Yang, Hexagon 2612.01454v1, Theorem 1.1
  and Sections 3–6. Their problem is the ordinary
  Goldbach error. Their bilinear lemma, prime
  extraction, incidence exchange, lift, and
  plane argument are direct antecedents here.
  Their Proposition 3.3 uses a strict excess
  over exponent \(19/8\); we must retain the
  left endpoint in the sense that **only the
  open interval** (11) is excluded. The group
  containing the original label, the last row
  of (15), and the two-dilation count (29)
  are important here.
* [S] Note 64r1, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  gives the weighted local and fourth-moment
  bounds and the transfer through the moving
  arc and frequency cutoffs. [A] Note 69, SHA-256
  e2766872185b2ed8976bf4e1d6ea3a290f3972fb63bf792a9d33a29b0a934ad1,
  gives the physical arithmetic comparison.
  The earlier working Note 32 compared against
  prime labels at fixed inverse-log thresholds
  outside a small exceptional set, using a
  different main term and not (3).
* For distinct semiprime questions compare
  N. Evans, *Correlations of almost primes*,
  Mathematical Proceedings of the Cambridge
  Philosophical Society, and Y. Li, Hexagon
  2612.02050v1 on cofactor projections. Our
  comparison concerns a moving, separated,
  two-label sum and its full squared distance
  from (2), not a solution of the resulting
  four-prime problem.

In particular the full individual norm of the
bilateral Vaughan sequence is still not known
here to have power \(7/3\). The exponent in (3)
is not asserted to reach \(7/3\).

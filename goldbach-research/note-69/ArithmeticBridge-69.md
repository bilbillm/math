# Two arithmetic comparisons for the signed B22 integral

**Research note 69.** 15 December 2026 UTC. AI-assisted paper draft.

We include all three-gcd classes, in particular the unit
class. We compare the original von Mangoldt integral with
a convolution of two explicitly centered prime weights.
The endpoint correction uses the true arc radii. With
the original short Möbius weights we give a second formula
using the actual two-prime equation and only the ordinary
one-dimensional Chebyshev function in the extra prime
terms. Both errors have squared sum at most \(N^{2+o(1)}\);
this is **not** such a bound on the integral itself. We
use the external Dirichlet critical-line theorem [D].

## 1. Two comparisons, with different scopes

For integers \(N\le n\le2N\) put \(L=1+\log N,\ Y=N^{1/3}\),
\(Q_n=\lfloor n^{1/3}\rfloor,\ U_n=\lfloor n^{1/16}\rfloor\),
\(\gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n\).
Let \(W_n\) consist of the arcs of radii \(\gamma_n/q\)
at all reduced \(t/q\) of denominators through \(Q_n\),
on the unit-mass circle. Write \(e(x)=\exp(2\pi i x)\).
For labels \(n^{1/4}<a,b\le Q_n\), use
\[
 T_n(a,b)=\int_{\mathbb T\setminus W_n} e(-n\theta)
   \sum_{U_n<k\le n/a}\Lambda(k)e(ak\theta)
   \sum_{U_n<l\le n/b}\Lambda(l)e(bl\theta)\,d\theta .              \tag{1}
\]
This has the original zero offset included. In contrast let
\(p(k)\) be \(\log k\) at primes and zero otherwise.
Use the finite arithmetic functions
\[
 \begin{split}
 c_q(m)&=\sum_{t\bmod q}^* e(-mt/q),\qquad
       h_q(a)={\mu(q/(q,a))\over\varphi(q/(q,a))},
             \qquad K_{a,q}=h_q(a)/a,\\
 S_{a,n}(m)&=\sum_{\substack{k>U_n\\ak=m}}p(k),\qquad
 R_{a,n}(m)=\sum_{q\le Q_n} K_{a,q}c_q(m),\qquad
 X_{a,n}=S_{a,n}-R_{a,n},\\
 P_n(a,b)&=\sum_{m=1}^{n-1}S_{a,n}(m)S_{b,n}(n-m),\qquad
 C_n(a,b)=\sum_{m=1}^{n-1}X_{a,n}(m)X_{b,n}(n-m).
 \end{split}                                                       \tag{2}
\]
Here and below a star denotes reduced numerators and
\((q,a),[q,a]\) denote gcd and lcm. The subtracted \(R\)
need not be supported on multiples of \(a\). Define
\[
 \begin{split}
 J_n^0(a,b)&=\sum_{q\le Q_n} c_q(n)K_{a,q}K_{b,q},\\
 B_n(a,b)&=\sum_{q\le Q_n}c_q(n)K_{a,q}K_{b,q}
        \int_{-\gamma_n/q}^{\gamma_n/q}
                {\sin^2(\pi n\beta)\over(\pi\beta)^2}\,d\beta,\\
 D_n^\partial(a,b)&=(n-1)J_n^0(a,b)-B_n(a,b).
 \end{split}                                                       \tag{3}
\]
Thus \(B\) is exactly the correction in [C] (Note 68).

Take the ordered classes
\(\mathfrak c=((a,b),(a,n),(b,n))=(r,d,e_0)\)
and the record convention of [T] (Note 66), Section 1.
Each class has its own two lists per respective label,
allowed to depend on \(N\) and the entire class. A record
has a coefficient \(u_i\), a vector \(x_i\) of fixed dimension
and a target interval; the other side uses \(v_j,y_j\).
Both intervals must contain \(n\) for a pair to be active.
The sum of absolute coefficients per list is at most
\(L^c\tau(a)^c\) or \(L^c\tau(b)^c\); list sizes are polynomial
in \(N\). In each coordinate the possible sums \(x_i+y_j\)
on the full lists of the class lie in \([-cL,cL]\) with
distinct values at least \(N^{-c}\) apart. Complexity
constants are fixed. For a kernel \(F\) put
\[
 \begin{split}
 Z_{n;\mathfrak c}(F)
 &=\sup_{\mathcal B}\left(\sum_{B_0\in\mathcal B}
 \left|\sum_{a,b\ \text{in class}}F_n(a,b)
      \sum_{\substack{i,j\ {\rm active}\\x_i+y_j\in B_0}}
              u_iv_j\right|^2\right)^{1/2},\\
 Z_n(F)&=\sum_{\mathfrak c} Z_{n;\mathfrak c}(F),\qquad
 {\cal V}(F)=\sum_{N\le n\le 2N} Z_n(F)^2 .
 \end{split}                                                       \tag{4}
\]
Use **all** classes, including \((1,1,1)\). The supremum
is over finite disjoint families of boxes, arbitrary
endpoint conventions, separately for each target and
class. Write \(\lesssim\) for an upper bound allowing a
factor \(O_\epsilon(N^\epsilon)\) for every \(\epsilon>0\).

**Theorem 1.** With [D], in the full convention (4),
\[
 {\cal V}(T-C-D^\partial)\lesssim N^2,\qquad
 Z_n(T-C-D^\partial)\lesssim N^{5/6},\qquad
 Z_n(D^\partial)\lesssim N^{2/3}.                                \tag{5}
\]
The two pointwise bounds even allow lists chosen anew
at \(n\). In particular replacing \(T\) by \(C\) in a
pointwise \(o(n)\) problem is reversible. The first
estimate retains \(D^\partial\), not just \(C\).

For the second comparison let
\[
 \begin{split}
 \vartheta(x)&=\sum_{k\le x}p(k),\qquad
 H_{a,n}=a\big(\vartheta((n-1)/a)-\vartheta(U_n)\big)-(n-1),\\
 J_n^\infty(a,b)&=\sum_{q\ge1}c_q(n)K_{a,q}K_{b,q},\\
 M_n(a,b)&=(H_{a,n}+H_{b,n})J_n^\infty(a,b).
 \end{split}                                                       \tag{6}
\]
The completed series is absolutely convergent at fixed
\(a,b,n\). It is zero unless \(r=d=e_0\); in the latter
case, writing \(v=(a/r)(b/r)(n/r)\), it is
\[
       {r\over ab}\prod_{\ell\mid v}{\ell\over\ell-1}
             \prod_{\ell\nmid v}\left(1-{1\over(\ell-1)^2}\right),
                                                                   \tag{7}
\]
with products over primes. Thus the extra term uses no
progressions of primes, and it vanishes also for odd \(v\).
Do not similarly complete \(B\).

**Theorem 2.** Use the structured lists described below.
With [D],
\[
       {\cal V}(P-T-B-M)\lesssim N^2,\qquad
       Z_n(P-T-B)\lesssim N^{5/6}.                                \tag{8}
\]
In fact the pointwise estimate in (8) holds for all
lists of (4), chosen anew if desired. Also \(Z_n(M)\lesssim
N^{2/3}\). Here \(P\) counts genuine prime pairs, not
prime powers.

The structured lists include the usual choice
of short weights
\[
              \alpha_n(a)=-\sum_{d_1\mid a,\ d_1\le U_n}\mu(d_1)
                                                                   \tag{9}
\]
on both sides and the strict separated gate
\(|\log(b/a)|>(1+\log n)^{3/50}\), with or without the
unmarked condition of Note 61. More generally:

* On each label take a product of a fixed number \(j_0\ge0\)
  of divisor sums as in (9), with possibly different
  upper cutoffs depending on the target and class.
  Retain the individual divisors \(d_i\) as indices in
  (4), with coefficient \(\prod_i(-\mu(d_i))\);
  the other side has its own choices. Use as coordinates
  fixed rational linear combinations of the logarithms
  of the labels and individual divisors. Thus disjoint
  boxes may further select divisor ranges, individual
  labels, products and ratios. The divisor tuples are
  ordered and repeated divisors are allowed.
* On each label one may also multiply by any function of
  modulus at most one of the occupancy bits of at most
  \(c\log L\) prime intervals, all primes in them at least
  \(\exp((\log N)^\eta)\), with fixed \(0<\eta<1\).
  Occupied means a prime in the interval divides the
  label but not \(n\). The intervals and the function may
  depend on the target and the class.

For this description in (4) use these active tuple weights
directly; arbitrary moving cutoffs and occupancy need not
be encoded by fixed target intervals. The bounds (5)
and the pointwise assertion of (8) hold for this convention
as well. Standard boxes in log labels include the separated
gate as two disjoint choices, so their sum costs only a
constant. At a fixed class the condition \(p\nmid n\) for a
prime \(p\mid a\) is simply \(p\nmid d\). Note 61 has
\(O(\log L)\) bands starting above \(\exp((\log n)^{\eta})\)
for a fixed small \(\eta\), and the marking decision is a
function of these bits.

The second comparison in mean square does **not** allow
arbitrary functions of the actual amplitudes in (9).
Theorem 1 with its general records does include the
original marking and amplitude tests encoded in [P]
(Note 65), Section 7. Neither theorem estimates \(C\)
or \(P-B-M\) at the error scale of the comparison.
No diagonal cancellation in these remaining sums is
assumed or concluded.

## 2. Fixed divisibilities and moving tests

Expand the three gcd equalities using
\[
 r\mid w\mid a,b,\qquad d\mid g\mid a,n,\qquad
 e_0\mid h\mid b,n,\qquad
 \mu(w/r)\mu(g/d)\mu(h/e_0).
\]
For fixed indices write \(G=[w,g],\ H=[w,h]\), so
\(G\mid a,\ H\mid b\). Discard empty cases and put
\(Q^+=Q_{2N}\), so \(G,H\le Q^+\). Fix label dyads
\(a\sim A,\ b\sim A'\) (half-open, of ratios two),
with \(N^{1/4}/2\le A,A'\le2Y\). We first seek estimates
at fixed indices, with coefficient bound \(\lesssim1\)
on each label. A squared estimate \(N^2/(GH)\) with
the allowed losses suffices: at fixed \(w,n\) there
are at most \(\tau(w)\tau(n)^4\) choices in the expansion,
including the classes. Cauchy therefore costs only a
subpower, and
\[
 N^2\sum_{g,h\le Q^+}{\tau(w)\tau(g)\tau(h)\over [w,g][w,h]}
                      \lesssim N^2/w^2 .                         \tag{10}
\]
Indeed \(\sum_{g\le Q^+}1/[w,g]\lesssim1/w\) by divisor
summation. Take square roots before adding \(w\). Pointwise
a bound \(N^\lambda/\sqrt{GH}\) suffices for \(N^\lambda\)
because \(G,H\ge w\). The same transfers apply on subsets
of targets, as needed for the divisibility tests.

Here are details of the reduction to fixed coefficients.
Use a common Fourier twist \(\exp(iu\cdot(x_i+y_j))\)
in place of the boxes. Linear comparisons between the
target and polynomial lists of local indices can use
ordered ranks, including ties in the prescribed order.
The Fourier series of an interval of rank differences
on a cycle longer than twice the rank range has total
coefficient mass \(O(L)\) by geometric summation.
This separates activation intervals and the moving label
bounds. For a multiplicative test one can instead use
a Fourier integral in the logarithm, retaining multiplicative
twists. For example \(m\le n\) for positive integers
\(m\le4N\) is a fixed interval test on
\(\log m-\log(n+1/2)\), with lower endpoint below the
whole range. Smooth at radius \((2N)^{-3}\) and truncate
at \((2N)^8\). This leaves lattice values unchanged up to
an arbitrarily small power error. The mass is \(O(L)\)
by bounded variation and rapid decay. A moving integer
cutoff can always be clamped to the full relevant range,
rounded and treated the same way, including an empty
choice. An interval uses two such tests. In all cases the
separating measure is common, with bounded target factors.

For the disjoint boxes use [P], (20). For fixed indices
choose the boxes at each target and dualize with **one**
normalization \(\sum_{n,B_0}|z_{n,B_0}|^2=1\).
Replace coordinate values by nearest cells, extend each
box to the corresponding cells, and smooth at radius
\(N^{-c-2}\). The products of cells are disjoint and
smoothing preserves grid values. The resulting functions
\(f_n\) for the linear combinations with coefficients
\(z_{n,B_0}\) satisfy
\[
               \int\left(\sum_n|\widehat f_n(u)|^2\right)^{1/2}
                        du\ll L^{O(1)} .
\]
This uses mixed first differences as in [P]; the grid
spacing for the structured choices follows by clearing
fixed rational denominators and using integer cross
products. One may truncate at a sufficiently large fixed
power of \(N\) with negligible error by smoothness. Cauchy
in \(n\) at each twist followed by integration proves the
transfer. This works also for one target; only finitely
many grid assignments matter. In all reductions the
truncation errors can beat any required fixed power since
the unsmoothed finite sums and the number of indices are
polynomially bounded.

For the structured weights use log separation throughout
on the label and divisor cutoffs. To separate a function
of the occupancy bits, first write it as a linear
combination of tests of **no** prime in a specified union
of intervals. Boolean inversion has cost at most
\(3^{c\log L}\), allowing bounded target factors. The
patterns can be indexed even when the intervals change,
by padding with empty intervals and using the union as
at most \(c\log L\) disjoint intervals at each target.
Take the static set of primes
\[
      {\cal P}=\{p:\exp((\log N)^\eta)\le p\le Q^+,\ p\nmid d\}
\]
on the left, using the given class divisor \(d\) also
on labels before Möbius inversion enforces exactness.
Each label has at most
\(K=\lceil 2L^{1-\eta}\rceil\) distinct such factors
for large \(N\). Expand avoidance by inclusion and
exclusion, using ordered distinct primes with factor
\((-1)^k/k!\) at size \(k\le K\). Separate each prime
interval by the log rule. The extra total mass is
at most \(L^{O(K+1)}=N^{o(1)}\), and the resulting
label multipliers, apart from signs, are
\[
 W_{\bf z}(a)={1\over k!}
    \sum_{\substack{p_1,\ldots,p_k\in{\cal P}\ \text{distinct}\\
                    p_i\mid a\ \text{for all }i}}
                             \prod_{i=1}^k p_i^{iz_i}.             \tag{11}
\]
The empty tuple has weight one. Their moduli are at
most \(\tau(a)\). The cumulative error bound in this
use of log separation still beats any fixed power:
before separation the number of unordered subsets is
at most \(\tau(a)\), the ordered sum uses the factorial,
and replacing the individual tests by their truncated
versions costs at worst a factor \(L^{O(K+1)}\).
Use \(e_0\) for the analogous construction on the right.

Consequently all the general fixed-coefficient estimates
below apply to the structured lists. For the extra
assertion in (8) the important additional fact is that
after separation their left weights on a label dyad
have the form, up to a fixed sign,
\[
        u_a=a^{iu}W_{\bf z}(a)\prod_{p\mid a} A_*(p),\qquad
        A_*(p)=\prod_{i=1}^{j_0}(1-p^{iv_i}),                    \tag{12}
\]
with real polynomially bounded twists. Indeed sum the
separated Möbius divisor variables independently over
all divisors of \(a\). The fixed dyad remains. This
explains why arbitrary extra functions of the label are
not allowed in that assertion.

## 3. All higher prime powers can be removed

Let \(T^{\rm pr}\) be (1) with \(p(k),p(l)\) in place
of \(\Lambda(k),\Lambda(l)\). We show
\[
       {\cal V}(T-T^{\rm pr})\lesssim N^2,\qquad
       Z_n(T-T^{\rm pr})\lesssim N^{5/6}.                        \tag{13}
\]
At fixed indices as in Section 2, put all upper physical
prefixes into multiplicative twists by log separation.
First restrict \(k\le2N/A\) on the left, so \(ak\le4N\)
before the prefix is imposed. The lower bound \(k>U_n\)
can use ranks. One wave in each difference has a power
\(k=t^j,\ j\ge2\), with \(j\ll L\). It is enough to
estimate
\[
      F(\theta)=
       \sum_{\substack{a\sim A\\ G\mid a}}u_a
             \sum_{1\le t\le V_j} b_t e(at^j\theta),
             \qquad V_j=(2N/A)^{1/j},                          \tag{14}
\]
for arbitrary \(|u_a|,|b_t|\lesssim1\). The separated
prefix gives twists of \(a\) and \(t\) individually.
By divisor counting and Parseval,
\(\int |F|^2\lesssim (A/G)V_j\lesssim N^{2/3}/G\).
The other wave has squared integral \(\lesssim N/H\)
in the same way. This gives the pointwise estimate.

For every \(\theta\) in the union of the complements
of \(W_n\) we have the stronger bound
\[
                         |F(\theta)|^2\lesssim N/G.              \tag{15}
\]
Use a reduced Dirichlet approximation to \(G\theta\) with
denominator \(s\le\lceil 4N/A\rceil\) and
\(\|sG\theta\|\le A/(4N)\), with the chosen numerator
at that distance. If \(sG\le Q_N\), reducing the
corresponding fraction of denominator \(sG\) would put
\(\theta\) in every \(W_n\), since
\(A/(4N)<\min\gamma_n\). Hence \(s\gg Y/G\).
Cauchy on the \(a\)-sum, expansion and geometric
summation give
\[
 |F|^2\lesssim {A\over G}
     \left\{{A\over G}V_j+
         \sum_{1\le m\le 2N/A}
                     \min(A/G,1/\|mG\theta\|)\right\}.
\]
Indeed each nonzero \(m=t^j-v^j\) occurs at most
\(\tau(|m|)\) times: for a positive difference, fix
its divisor \(t-v>0\) and use strict monotonicity in
\(v\). Negative differences have the same bound.
The last sum is
\(\lesssim (1+N/(As))(s+A/G)\lesssim N/A\):
in blocks of length at most \(s/2\) the phases are
separated by \(1/(2s)\), by the approximation, with
singleton blocks if \(s=1\). Also \(A V_j\ll N/A\)
since \(A^3\ll N\). This proves (15).

As in [C], Section 6, the moving complement of \(W_n\)
splits into \(O(L^2)\) levels, each selecting one
of a family of disjoint sets. Use the fixed exterior
of the enlarged arcs of radii \(\Gamma/q\) through
\(Q^+\), where \(\Gamma=\max\gamma_n\), then the
denominator suffix and the remaining radial suffix
inside them. The enlarged arcs are disjoint for large
\(N\); order each list and split prefixes or suffixes
into binary intervals. Discard unused sets. On targets
making a fixed selection Bessel costs at most the
integral of the squared product over the selected set.
Sum over the disjoint sets and use (15) and Parseval
on the other wave. This costs \(\lesssim N^2/(GH)\)
at fixed indices and proves (13) by (10).

## 4. A local bound up to the whole circle

Write \(W^+\) for the enlarged arcs just used. For
this section and the next keep the physical prefixes
as interval restrictions. For integer intervals
\(I\subset[1,2N]\), take fixed waves
\[
  S_I(\theta)=\sum_{\substack{a\sim A,\ G\mid a\\ ak\in I}}
                   u_a p(k)e(ak\theta),\qquad
  K_q=\sum_{a\sim A,\ G\mid a}u_a K_{a,q},\qquad
                          |K_q|\lesssim 1/[q,G].                \tag{16}
\]
The last bound follows from
\(|h_q(a)|\ll (q,a)(1+\log q)/q\) and
\(\sum_{b\mid q}b/[G,b]\le\tau(q)(q,G)/G\).
The estimates of [C] allow coefficients \(\lesssim1\)
throughout, by scaling out an arbitrarily small power.
Allow also a compact correction
\[
 S_I(\theta)=\sum_{\substack{m\in I,\ G\mid m\\m\ll AN^{1/16}}}
                    \xi_m e(m\theta),\qquad K_q=0,
                             \qquad |\xi_m|\lesssim1.
\]
Use this to subtract \(k\le U_n\) by ranks after first
restricting that subtraction to \(m\le2A U_{2N}\).
For a reduced center \(t/q,\ q\le Q^+\), set
\[
 D_I(\beta)=\sum_{m\in I}e(m\beta),\qquad
 E_I(t,q,\beta)=S_I(t/q+\beta)-K_q D_I(\beta).
\]
On \(W^+\) the center is unique. Elsewhere this
notation is indexed by the center, with
\(-1/2\le\beta\le1/2\).

For any disjoint family of intervals \(I\), put
\(A_q=A(q,G)/G\). For \(1\le T_0\le N\),
\(R=\min(T_0/N,1/2)\), we have
\[
 \begin{split}
 \sum_t^*\sum_I\int_{|\beta|\le R}|E_I(t,q,\beta)|^2d\beta
       &\lesssim (A_q+qT_0)/G,\\
 \sum_t^*\sum_I |E_I(t,q,\beta)|^2
       &\lesssim N(A_q+qT_0)/G \qquad (|\beta|\le R).
 \end{split}                                                       \tag{17}
\]
On any interval \(D\) of one sign with
\(T_0\le N|\beta|\le2T_0,\ |\beta|\le1/2\),
if \(qT_0\gg Y\) then
\[
 \sum_t^*\sum_I\left|\int_D E_I(t,q,\beta)
                     \kappa(\beta){d\beta\over\beta}\right|^2
       \lesssim Nq/G,\qquad
 \kappa(\beta)={\beta e(\beta)\over e(\beta)-1}.                 \tag{18}
\]
Use its smooth extension at zero.

We give details since [C] used a smaller displacement
range. For the compact correction take
\(X_0\ll A N^{1/16}\) covering its support. Orthogonality
over all numerators bounds the pointwise square sum by
\(\lesssim (X_0/G)(q+X_0(q,G)/G)\lesssim Nq/G\),
using \(X_0^2\ll N\). This suffices also in (18) by
direct integration. For (16) first take the continuous
model in [C], (5), on \(I^\circ=(u-1,v]\) if
\(I=[u,v]\cap\mathbb Z\). Replacing its integral by
\(D_I\) makes an \(O(1)\) change before multiplication
by \(K_q\): subtract the two geometric formulas,
using the removable singularity at zero. The pointwise
squared cost over the intervals and numerators is
\(\lesssim Nq/[q,G]^2\), sufficient for (17) and,
by direct integration, (18).

For the continuous model intersect the intervals with
each physical dyad \([X,2X)\). At \(|\beta|\le R\)
the pointwise and integrated square sums on this dyad
are respectively at most, in the convention \(\lesssim\),
\[
 \begin{split}
  &{X\over G}\big(A_q+q(1+XR)\big)+q(A/G)^2,\\
  &{1\over G}\big(A_q+q(1+XR)\big)+Rq(A/G)^2 .
 \end{split}                                                       \tag{19}
\]
The pointwise bound holds also with the multiplier
\(X/m\) on the wave and \(X/x\) on the continuous
model when \(X\ge2\).

For \(GR\le1\) these are the bounds of [C], (8).
In its proof, which rescales displacements by \(G\),
the local character estimate [S], (7) is used in its
stated range of rescaled radii through one. The
polynomial truncation heights there are unchanged:
the phase parameter \(X\beta\) has modulus
\(O(N/G)\), and the log-interval cutoff in [C],
(9) still uses height at most \((2N)^8\). Its proof
keeps the nonunit cost \(q(A/G)^2\) explicitly; no
assumption that the long dyad exceeds the short one
is needed. Replacing \(\Lambda\) by the prime weight
preserves [S], (8) by the \(O(\sqrt P L^2)\) absolute
mass of higher powers on a long dyad of length \(P\).
No larger error enters the character calculation.
In particular [C], (9) and the ensuing single-twist
argument still give the **vector** estimate, including
for the integrated square sum.

If \(GR>1\), the wave is periodic with period \(1/G\).
Parseval on periods for each numerator bounds the
integrated square sum by \(\lesssim qRX/G\). At a
point, orthogonality over all numerators gives
\(\lesssim (X/G)(q+X(q,G)/G)\) by counting available
multiples of \(G\) per residue class. The continuous
model costs \(\lesssim qX/[q,G]^2\) by Plancherel
on the line and \(\lesssim qX^2/[q,G]^2\) at a point.
The reciprocal multiplier is bounded on the stated
dyads, including on their real intervals. These bounds
give (19) since \(1/G<R\).

Summing (19) proves (17), using \(A^2\ll N\).
For (18) use the pointwise part with
\(R=\min(2T_0/N,1/2)\), integrating directly if
\(XT_0\le N\), and by parts otherwise. Since the
antiderivative is the reciprocal-multiplier error
divided by \(2\pi i X\), and \(\kappa\) has bounded
first derivative, the squared cost is
\[
 \lesssim\min(1,N^2/(XT_0)^2)
    \left\{(X/G)\big(A_q+q(1+XT_0/N)\big)+q(A/G)^2\right\}
                              \lesssim Nq/G .
\]
Here \(A_q\ll Y\ll qT_0\); at \(X=1\) only direct
integration is needed. This proves (18).

## 5. Extending just the mixed integrals

Let a prime on a wave denote the second side, with
divisor \(H\). Use the subscript \(n\) for the prefix
\(I=[1,n]\). Write
\[
 I_n(a,b)=\sum_{q\le Q_n} K_{b,q}
       \sum_{U_n<k,\ ak<n}p(k)c_q(n-ak) -(n-1)J_n^0(a,b).
                                                                   \tag{20}
\]
We claim that \(F=P-T-B-I-I^{\rm op}\), where the
superscript exchanges the labels, satisfies
\[
                 {\cal V}(F)\lesssim N^2,\qquad
                 Z_n(F)\lesssim N^{5/6}.                         \tag{21}
\]
By (13) use \(T^{\rm pr}\). Thus the starting difference
\(P-T^{\rm pr}\) is the product integral over \(W_n\)
with phase \(e(-n\theta)\).

At fixed indices on \(W_n\) expand the waves into
\(K_qD_n+E_n\) and its primed analogue. The product of
the two models gives \(B\) with discrete rather than
continuous kernels. Passing to the continuous expression
costs \(\lesssim1\) even after absolute summation over all
label pairs. Indeed the kernels differ by \(O(1)\),
have integrals of absolute value \(O(L)\) on the
displacement interval, and the sum over the center
numerators is \(c_q(n)\). For later use,
\[
 \sum_{a}|K_{a,q}|\lesssim 1/q\quad(q\le Q^+),\qquad
 |c_q(n)|\le(q,n),\qquad \sum_{q\le Q^+}(q,n)/q\lesssim1          \tag{22}
\]
by divisor summation. The absolute sum here and in
similar pointwise estimates tolerates the list masses
since all are subpower and the boxes are disjoint.

For \(E_nE'_n\) use the binary masks of [C], Section 4,
on \(W_n\) and the two physical prefixes. At fixed
levels each selection is from a disjoint family, and
the models are additive in the physical intervals.
Bessel on each selection followed by summation costs
at most
\[
              \int_{W^+}\sum_I|E_I|^2\sum_{I'}|E'_{I'}|^2 .
\]
By (17) the pointwise bound on the first sum is
\(\lesssim NY/G\), and the integral of the second
is \(\lesssim Y^2/H\), using \(T_0=1+N\Gamma/q\)
and summing in \(q\) for the integral. This gives
\(\lesssim N^2/(GH)\) in square and, by Cauchy with
the integrated bounds, \(\lesssim Y^2/\sqrt{GH}\)
pointwise.

Now in \(E_n K'_qD_n\) extend the displacement integral
separately at every center through \(Q_n\) to
\([-1/2,1/2]\). Discrete orthogonality gives exactly
(20): the two positive physical frequencies sum to
\(n\), and for the model-model subtraction there are
\(n-1\) choices. The center sum gives \(c_q(n-ak)\)
on the true prime term. The short corrections have
zero model. Do the same for the reversed mixed product.
We bound the price of these extensions next.

The extra tails have \(q|\beta|>\gamma_n\).
Split by signs, \(q\sim D_0,\ T_0\le N|\beta|<2T_0\),
where \(qT_0\gg Y\) and \(T_0\ge1\).
Write \(\ell_q=[q,H]\). By (17) the integrated square
sum at fixed \(q\) costs \(\lesssim qT_0/G\).
The pointwise contribution of this band, at a single
target, is therefore
\[
 \lesssim \sum_{q\sim D_0}
       {N\over T_0\ell_q}\sqrt{qT_0/N}\sqrt{qT_0/G}
       \lesssim {\sqrt{N/G}\,Y\over H},
\]
using \(\sum_{q\le Q^+}q/[q,H]\lesssim Y/H\).
This suffices for the second bound in (21).

For the squared bound use
\[
           D_n(\beta)=(e(n\beta)-1)\kappa(\beta)/\beta .
\]
For the \(-1\) endpoint retain the phase
\(e(-n(t/q+\beta))\). Split the two target tests
\(q\le Q_n,\ q|\beta|>\gamma_n\) into binary levels.
The radial levels order the strips cut by the \(O(N)\)
possible values of \(\gamma_n\). Disjointness is now
in **indexed** triples \((q,t,\beta)\), not necessarily
on the circle. At one circle point the overlap is
\(O(1+D_0^2 T_0/N)\) by spacing of the centers.
Use Cauchy over this overlap and Bessel on each selection,
including the physical prefix of \(E_n\). Summing over
the disjoint choices at fixed levels costs
\[
 \lesssim (1+D_0^2 T_0/N){N^2\over G}
       \sum_{q\sim D_0}{q\over \ell_q^2 T_0}
                      \lesssim {N^2\over GH}.                   \tag{23}
\]
Indeed \(D_0^2\ll N,\ \sum_{q\le Q^+}q/[q,H]^2\lesssim1/H\),
the latter by divisor summation.

For the other endpoint only \(e(-nt/q)\) remains.
If \(D_0T_0>C YL^2\) for a sufficiently large constant
\(C\), the radial test on this band always holds.
By spacing, for coefficients \(b_{qt}\),
\[
 \sum_{n\in\mathcal J}\left|\sum_{q\sim D_0}\sum_t^*
               b_{qt}e(-nt/q)\right|^2
       \lesssim (Z+D_0^2)\sum_{q,t}^*|b_{qt}|^2                  \tag{24}
\]
on any interval of length \(Z\ge1\), by the geometric
sum and absolute row sums. Use the whole target interval
with \(Z\asymp N\), splitting the moving denominator
and physical prefixes into binary levels. Use (18)
times \(|K'_q|^2\) for the coefficients, summing
the right side over disjoint denominator and physical
choices at a level. This gives
\(\lesssim (N^2/G)\sum q/\ell_q^2\lesssim N^2/(GH)\).

In the remaining bands we give the details for the
moving lower radial endpoint. As in [C], Section 5,
divide the targets into \(O(T_0)\) intervals of lengths
at most \(Z=\lceil N/T_0\rceil\), also cutting at
changes of the base-two floor. Use a representative
\(\gamma_*\) from each interval. Here
\(D_0^2 T_0\ll Y^2L^2\ll N\). For the frozen radial
test the displacement set per \(q\) is an interval,
so (24), (18) give the last estimate with \(N\)
replaced in its large-sieve factor by \(O(T_0 Z)=O(N)\).
In all bounds discard denominators for which a tail
cannot occur anywhere in the band and target range.

For the difference the displacement changes in units
of \(1/N\) by at most
\[
 {N|\gamma_n-\gamma_*|\over q}
 \ll L^2\left({Y\over qT_0}+{1\over q}\right)\ll L^2 ,
\]
by the derivative of \(n^{-2/3}\) and the rounding
of \(Q_n\), since \(qT_0\gg Y\). At fixed
\(u=N(|\beta|-\gamma_*/q)\) the signed difference
of indicators is
\[
       {\bf1}_{uq>N(\gamma_n-\gamma_*)}-{\bf1}_{u>0}.
\]
The first is another denominator prefix or suffix.
Intersect its binary levels with those for \(Q_n\);
the resulting families stay disjoint at fixed levels.
The band and sign at this \(u\) are imposed before
using (24). The coefficient differential has modulus
\(\ll |K'_q E_I|\,du/T_0\). By the pointwise line of
(17), (24), and Minkowski over \(|u|\ll L^2\),
the squared cost over the blocks is
\[
               \lesssim {N^2\over G}
                     \sum_{q\sim D_0}{q\over\ell_q^2 T_0}
                      \lesssim {N^2\over GH}.
\]
The roles interchange on the reversed mixed product.
This proves (21) after Section 2.

## 6. The centered convolution

All products in this section mean additive convolution
at \(n\) on \(1\le m<n\). In particular
\((S_a*R_b)(n)=I_n(a,b)+(n-1)J_n^0(a,b)\), suppressing
the subscript \(n\) on the inputs. We show
\[
 \begin{split}
 E^R_n(a,b)&=(R_a*R_b)(n)-(n-1)J_n^0(a,b),\\
 {\cal V}(E^R)&\lesssim N^{5/3},\qquad Z_n(E^R)\lesssim Y^2 .
 \end{split}                                                       \tag{25}
\]
For the squared bound we can use absolute summation over
classes as in (10) with a minor adjustment detailed below.

At fixed divisibilities after log or rank separation
the fractions \(\xi=t/q,\ \zeta=v/s\) have respective
coefficients \(K_q,K'_s\) as in (16), through \(Q_n\)
on both sides. Use positive signs for both Ramanujan
expansions by symmetry. Equal fractions give exactly
the subtracted term. For unequal fractions the geometric
sum is
\[
          {e(n\xi)-e(n\zeta)e(\xi-\zeta)\over e(\xi-\zeta)-1}.
\]
For any \(\xi=t/q\) of denominator \(q\le Q^+\),
\[
       \sum_{s\le Q^+}\sum_{v:\ v/s\ne\xi}^*
                   {|K'_s|\over\|\xi-v/s\|}\lesssim Y .           \tag{26}
\]
Indeed use \(|K'_s|\lesssim 1/s\) and the full grid
at \(s\), omitting equality on the circle. The cost
after this factor is at most a subpower times
\(L+1/\|s\xi\|\), omitting the reciprocal at zero.
Periodicity in \(s\) modulo \(q\) bounds the sum by
\(\lesssim (1+Y/q)q\lesssim Y\).
Summing over \(\xi\) absolutely costs
\(\lesssim Y\sum q/[q,G]\lesssim Y^2/G\);
by symmetry we can use \(Y^2/\sqrt{GH}\).

For the \(e(n\xi)\) term split both denominator
prefixes into binary levels and apply (24) on the
full target range to the \(\xi\) coefficients.
The sublists of \(q\) at a level are disjoint.
For fixed \(\xi\), the sum of the squared inner
coefficients over disjoint \(s\)-sublists is bounded
by the square of the full absolute sum (26).
This costs \(\lesssim NY^2\sum q/[q,G]^2
\lesssim NY^2/G\); the second term similarly costs
\(\lesssim NY^2/H\). To avoid a loss in summing the
classes we give the following sharper weighted form
of (26).

For fixed \(q,s\), over both full grids excluding
equality, every nonzero difference in the grid of
denominator \([q,s]\) occurs \((q,s)\) times. Thus the
sum of reciprocal distances is \(O(qs L)\).
It follows that the sum of the left side of (26) over
all reduced \(t\) at \(q\) is
\(\lesssim q\sum_{s\le Q^+}s/[s,H]\lesssim qY/H\).
Multiply this by (26) to bound the sum of its squares
by \(\lesssim qY^2/H\). Substitution in (24) gives
\(\lesssim NY^2/(GH)\) and likewise for the second
term. This proves (25) via (10).

Expanding the centered convolution in (2) now gives
\[
      C=P-I-I^{\rm op}-(n-1)J^0+E^R.
\]
Consequently (21), (25) give the first two assertions
of (5). For the last, the full real integral of the
squared sine kernel in (3) is \(n\) by Plancherel,
and its missing part is \(O(q/\gamma_n)\).
Use (22) and \(1/\gamma_n\ll N^{2/3}\), including
the change from \(n\) to \(n-1\).

For the pointwise assertion of (8), the mixed product
on \(W_n\) before extension has modulus at most
\[
    \lesssim (Y^2/G)^{1/2}(N/H)^{1/2}
\]
by (17) and the squared model integral, bounded by
\(\lesssim N\sum_{q\le Q^+}q/[q,H]^2\) by Parseval for
\(D_n\). With the pointwise tail bound in Section 5
this gives \(Z_n(I)\lesssim N^{5/6}\) and likewise
for the reverse. Use (21).

## 7. Short character sums after moving prime tests

We prove the extra estimate for the structured weights.
For \(g_1\mid q\le Q^+\), put \(s=q/g_1\), \(l=[g_1,G]\).
If \(\chi\) is a nonprincipal character modulo \(s\)
and the twists have any fixed polynomial bound in \(N\),
then for (12)
\[
  \left|\sum_{\substack{a\sim A,\ G\mid a\\ (a,q)=g_1}}
                    u_a\chi(a/g_1)\right|\lesssim \sqrt{A/l}.
                                                                   \tag{27}
\]
This also permits any further interval on the label
dyad. We can assume \(l\le2A\) and \((l/g_1,s)=1\).
Writing \(a=lm\), the condition \((m,s)=1\) is enforced
by the character; the fixed factor \(\chi(l/g_1)\)
has modulus one. We detail the proof to address the
growing number of simultaneous moving tests.

For nonprincipal \(\chi\) and fixed \(\delta>0\) small,
\[
      |L(z,\chi)|+|1/L(z,\chi)|\lesssim1
          \qquad(1/2+\delta\le\Re z\le 2)                      \tag{28}
\]
on any fixed polynomial range of imaginary parts.
Indeed [D] gives nonvanishing on \(\Re z>1/2\), also
for imprimitive characters by their extra Euler factors.
On the disk centered at \(2+i\Im z\) of radius
\(3/2-\delta/8\) take the logarithm normalized at the
center by the Euler product. Partial summation using
periodicity gives a polynomial bound on the function.
Borel--Carathéodory gives \(O_\delta(L)\) for the
logarithm on radius \(3/2-\delta/4\); it is bounded
absolutely on radius \(1/2\). Three circles at radius
\(3/2-\delta/2\) gives \(O_\delta(L^{1-c_\delta})\)
for a \(c_\delta>0\). Exponentiate. As in [S], (8),
we also have uniformly on these polynomial twist ranges
\[
           \left|\sum_{p\le x}\chi(p)p^{it}\log p\right|
                       \lesssim \sqrt x
                  \qquad (2\le x\le2N).                        \tag{29}
\]
For example use the logarithmic derivative on
\(\Re z\ge1/2+\delta\) in truncated Perron, by Cauchy
on a slightly smaller disk. The arbitrary small
\(\delta\) is absorbed in the subpower convention.
Subtracting all higher prime powers costs
\(O(\sqrt x L^2)\).

Consider first the series in \(m\) with coefficients
\(\chi(m)\prod_{p\mid lm} A_*(p)\), leaving out \(W\)
and absorbing the power \(m^{iu}\) by shifting the
argument. Write \(y_p=\chi(p)p^{-z}\). The Euler product
for \(\Re z>1\) is
\[
     {\cal D}(z)=\prod_{p\mid l}{A_*(p)\over 1-y_p}
         \prod_{p\nmid l}\left(1+{A_*(p)y_p\over 1-y_p}\right).
\]
In the strip of (28) it is holomorphic and
\(\lesssim1\). To see this, extract
\[
 \prod_{J\subset\{1,\ldots,j_0\}}
       L\left(z-i\sum_{i\in J}v_i,\chi\right)^{(-1)^{|J|}}.
\]
The first-order coefficients match for \(p\nmid l\);
the remaining factors there are \(1+O_{j_0}(p^{-2\Re z})\)
for all sufficiently large primes. Small primes cause
no poles. At \(p\mid l\) the residual factors are
bounded by constants depending on \(j_0,\delta\),
and \(C^{\omega(l)}\lesssim1\) for fixed \(C\), where
\(\omega\) counts distinct prime factors. This proof
does not require the residual factors to be nonzero.

Inserting \(W_{\bf z}(lm)\) from (11) multiplies the
last Dirichlet series by
\[
 {1\over k!}\sum_{p_1,\ldots,p_k\in{\cal P}\ \text{distinct}}
                   \prod_{i=1}^k p_i^{iz_i} b(p_i),\qquad
 b(p)=\begin{cases}
 1,&p\mid l,\\
 A_*(p)y_p/(1+(A_*(p)-1)y_p),&p\nmid l .
 \end{cases}                                                       \tag{30}
\]
This is the Euler factor for requiring divisibility
of \(lm\) by \(p\) relative to its full factor.
Only large primes occur, so the indicated denominators
stay bounded away from zero in the strip. When \(p\mid l\)
no division by \(A_*(p)\) is used.

For every real polynomially bounded \(v\),
\[
   \left|\sum_{p\in{\cal P}}p^{iv}b(p)\right|\ll_{j_0,\delta} L^{O(1)}.
                                                                   \tag{31}
\]
Indeed primes of \(l\) cost \(O(L)\); otherwise the
first-order term is a sum of \(2^{j_0}\) signed
character twists with weight \(p^{-\Re z}\).
Omitting prime divisors of \(d l\) costs \(O(L)\).
Use (29) with its subpower taken in the **summation
scale** as follows: the Perron proof gives
\(O_\delta(x^{1/2+\delta/2} L^{O(1)})\) for every
\(2\le x\le2N\) by placing the line at
\(1/2+\delta/2\); the logarithmic derivative there
is \(O_\delta(L)\) by the disk bound before
interpolation. Partial summation with \(1/\log p\)
now gives (31); the remaining \(O_{j_0}(p^{-2\Re z})\)
terms are absolutely summable. For a block of
\(r_1\ge2\) coincident primes the analogous sum with
\(b(p)^{r_1}\) is also \(O_{j_0,\delta}(L)\) in
absolute mass, since \(|b(p)|\le1\) off \(l\) for
these large primes and \(|b(p)|^2\ll_{j_0}p^{-1-2\delta}\)
there.

Remove the distinctness in (30) by inclusion and
exclusion on set partitions. A block of size \(r_1\)
has coefficient \((-1)^{r_1-1}(r_1-1)!\); this follows
also by grouping permutations by cycle supports and
using the alternating sum over each equality class.
The absolute sum of coefficients is \(k!\). By (31)
the whole factor is bounded by \(L^{O(k+1)}=N^{o(1)}\).
Thus the series with (11) inserted still satisfies the
bound in (28) for its modulus. This works even for
\(k\) growing as in Section 2.

Finally use truncated Perron at half-integer endpoints
for \(m\asymp A/l\), starting at real part 2 and
shifting to \(1/2+\delta\), at height \(N^B\) for
a sufficiently large fixed \(B\). The coefficients
before the \(m^{iu}\) twist have moduli at most
\(\tau(lm)^{j_0+1}\). At an endpoint \(x'\ll N\),
\(|\log(x'/m)|\gg1/N\); hence the truncation error is
\(\lesssim N^{3-B}\) by the absolutely convergent
series of these bounds on the starting line.
The horizontal integrals are negligible by (28)–(31).
The vertical integral costs
\(\lesssim (A/l)^{1/2+\delta}\); endpoints below the
first integer may simply be discarded. Taking
\(\delta\) arbitrarily small proves (27).

## 8. Only ordinary prime sums in the linear correction

For the structured weights it remains to show
\[
      {\cal V}\big(I-H_{a,n}J_n^0\big)\lesssim N^2.               \tag{32}
\]
Here the second kernel means multiplication on the
first label. At fixed indices subtract from (20) the
part obtained by replacing \(e(tak/q)\) by \(h_q(a)\)
inside each reduced numerator sum. That part, including
the subtraction of \((n-1)J_n^0\), is exactly
\(H_{a,n}J_n^0(a,b)\).

Use (12), separate \(ak<n,\ k>U_n\) by the log rule,
first keeping \(1\le k\le 2N/A\), and take the
denominator prefix by ranks. After bounded target
factors the difference has the form
\[
 \begin{split}
 &\sum_{q\le Q^+}\pi_q K'_q\sum_t^*e(-nt/q)F(t,q),
                  \qquad |\pi_q|\le1,\\
 F(t,q)&=\sum_{\substack{a\sim A\\G\mid a}}u_a
      \sum_{k\le 2N/A}p(k) k^{iv}
                  \big(e(tak/q)-h_q(a)\big).
 \end{split}                                                       \tag{33}
\]
Put \(g_1=(a,q),\ s=q/g_1\). The nonunits \(k\)
in a group are prime divisors of \(s\), costing together
over the groups \(\lesssim A/G\) at each numerator.
On units, the difference is the sum over nonprincipal
characters modulo \(s\) of
\[
 c_{g_1,\chi}(t)\chi(a/g_1)\chi(k),\qquad
 c_{g_1,\chi}(t)={1\over\varphi(s)}
                    \sum_{u\bmod s}^{*}e(tu/s)\overline{\chi(u)}.
\]
Here reduction of \(t/q\) is used to identify the
principal coefficient. Bound the sum of squares of
the resulting nonprincipal expansion over reduced
numerators by the sum over **all** numerators of that
same expansion. By [S], (9), distinct pairs
\((g_1,\chi)\) have orthogonal coefficient vectors
of squared norm \(q/\varphi(s)\), since their
additive supports are the reduced grids. Using
(27), (29) gives
\[
 \sum_t^* |F(t,q)|^2
  \lesssim q(A/G)^2+
       \sum_{g_1\mid q}{q\over\varphi(s)}\varphi(s)
                           {A\over [g_1,G]}{N\over A}
  \lesssim Nq/G .                                                  \tag{34}
\]
Thus (24) on the full target interval, using all
fractions through \(Q^+\) with spacing at least
\((Q^+)^{-2}\), costs
\[
          \lesssim {N^2\over G}
                   \sum_{q\le Q^+}{q\over[q,H]^2}
          \lesssim {N^2\over GH}.
\]
This proves (32) by Section 2. No character estimate
on the other short label was needed for this orientation.

To complete the correction in (32), note from [D] with
conductor one that
\(\vartheta(x)=x+O_\epsilon(\sqrt x\, N^\epsilon)\) for
\(2\le x\le2N\), by the principal version of [S], (8),
summed over dyads with zero twist, and removal of powers.
Consequently
\[
             |H_{a,n}|\lesssim \sqrt{Na}+aU_n
                           \lesssim N^{2/3}.
\]
For every positive integer \(q\),
\(\sum_a |K_{a,q}|\ll L\tau(q)(1+\log q)/q\):
sum over divisors of \(q\) in the bound of (16).
Therefore the tail of \(J_n^\infty\) after absolute
summation over all label pairs is
\[
 \lesssim \sum_{q>Q_n}{(q,n)\tau(q)^2(1+\log q)^2\over q^2}
                            \lesssim 1/Y .
\]
For the last inequality absorb an arbitrarily small
power of \(q\) and sum on multiples of each divisor
of \(n\), splitting at \(Q_n\). The full absolute sum
is \(\lesssim1\) by (22). Thus completing the linear
correction costs \(\lesssim N^{1/3}\) pointwise in
(4), and \(Z_n(M)\lesssim N^{2/3}\).

For completeness, in the Euler product before division
by \(ab\) let the three valuations at a prime \(\ell\)
of \(a,b,n\) have minimum \(v_0\) of multiplicity \(j\).
The terms through exponent \(v_0\) sum to \(\ell^{v_0}\),
the next is
\(\ell^{v_0}(\ell-1)(-1/(\ell-1))^j\), and the rest
are zero, by the prime-power formula for \(c_q\).
A unique minimum occurs somewhere precisely off the
diagonal. Otherwise the respective factors after
removing \(\ell^{v_0}\) for \(j=2,3\) give (7).
This proves (6)–(8) from (21) and (32) in both
orientations.

## 9. Inputs and distinctions

* [D] External primitive Dirichlet critical-line theorem
  including conductor one in OpenAI family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1, as in [S].
  We did not rebuild this input. [S] Note 64, revision 1,
  *A scale-weighted mean square for the signed B22 integrals*,
  SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f.
  Its Section 2 is used for the local estimates.
* [P] Note 65, *Divisor classes of the target in the two
  signed B22 integrals*, SHA-256
  692ace5a107330c81b0bd01f29f0d8c0da30cfeca7f6e4de4fae1df073820897.
  [T] Note 66, *Three simultaneous gcd tests in the signed
  B22 integrals*, SHA-256
  2e624ec8f7d442bfc77013b2063e5cd583de6969ba33e1a657294934907118f5.
  These give the variation convention and class transfers.
* [C] Note 68, *A square-root error on average after endpoint
  correction*, SHA-256
  ef54fff240e9ab694e9b21099676a1449a92559211998d2a6e72647deba5e502.
  It treats \(T+B\) off the diagonal; we need its local
  estimates and upper endpoint argument. The two signed
  examples of Note 67 are consistent with both comparisons.
* A. D. Droll, Hexagon 2611.01394v1, Sections 1.3, 2.2
  and 3, uses the Ramanujan centering at the cube-root
  scale and its self-convolution for ordinary Goldbach.
  In particular (2) at formal label one uses his model
  for \(R\); (25) is related to his Lemma 2.3(3).
  This is not a claim of novelty for centering.
  Y. Li, Hexagon 2612.02050v1, studies cofactor projections
  for a fixed sum, and T. Zhou, L. Zou, K. Yang, X. Miao
  and T. Yang, Hexagon 2612.01454v1, study the ordinary
  Goldbach mean square. The comparisons here retain the
  weighted B22 coefficients, moving cuts and all three
  gcd tests. They do not improve an exponent for the
  ordinary binary Goldbach error.

The estimates concern the von Mangoldt branch. No estimate
of this strength for the other Vaughan branch, nor a
pointwise solution of the signed B22 problem, follows here.

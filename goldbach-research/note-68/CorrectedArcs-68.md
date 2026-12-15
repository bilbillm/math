# A square-root error on average after endpoint correction

**Research note 68.** 15 December 2026 UTC. AI-assisted paper draft.

For the off-diagonal gcd classes of the signed von Mangoldt
integral, the squared bound \(N^{7/3+o(1)}\) is sharp before
correction. We identify a finite, explicit, label-level term.
After adding it the squared bound is \(N^{2+o(1)}\), with
absolute summation between classes and quadratic variation
within each class. The correction retains the original
denominator cutoff and the actual radii. Its completion
would give zero and would not work. We use the external
Dirichlet critical-line theorem [D].

## 1. Statement

Take \(N\le n\le2N\) integral, \(L=1+\log N,\ Y=N^{1/3}\),
\(Q_n=\lfloor n^{1/3}\rfloor,\ U_n=\lfloor n^{1/16}\rfloor\)
and \(\gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n\).
Use mass one on the circle and put \(e(x)=\exp(2\pi ix)\).
Let \(W_n\) be the union of the arcs of radii \(\gamma_n/q\)
at reduced fractions of denominators \(q\le Q_n\).
With labels \(n^{1/4}<a,b\le Q_n\), put
\[
 \begin{split}
 T_n(a,b)&=\int_{\mathbb T\setminus W_n} e(-n\theta)
    \sum_{U_n<k\le n/a}\Lambda(k)e(ak\theta)
    \sum_{U_n<l\le n/b}\Lambda(l)e(bl\theta)\,d\theta,\\
 c_q(n)&=\sum_{t\bmod q}^* e(-nt/q),\qquad
 h_q(a)={\mu(q/(q,a))\over\varphi(q/(q,a))},\\
 B_n(a,b)&={1\over ab}\sum_{q\le Q_n} c_q(n)h_q(a)h_q(b)
           \int_{-\gamma_n/q}^{\gamma_n/q}
                 {\sin^2(\pi n\beta)\over(\pi\beta)^2}\,d\beta .
 \end{split}                                                      \tag{1}
\]
A star means reduced numerators. In particular \(B_n\)
contains no long prime sums. It uses the integral at the
actual endpoints, not an asymptotic tail approximation.

Take exactly the classes, records and boxes of [T]
(Note 66), Section 1. The ordered triple
\(\mathfrak c=((a,b),(a,n),(b,n))=(r,d,e_0)\) is
off the diagonal if its three gcds are not all equal.
For clarity, for a kernel \(F_n(a,b)\) write
\[
 \begin{split}
 Z_{n;\mathfrak c}(F)
    &=\sup_{\mathcal B}\left(\sum_{B\in\mathcal B}
       \left|\sum_{a,b\ \text{in class}} F_n(a,b)
         \sum_{\substack{i,j\ {\rm active\ at}\ n\\ x_i+y_j\in B}}
                      u_i v_j\right|^2\right)^{1/2},\\
 {\cal V}(F)&=\sum_{n=N}^{2N}
     \left(\sum_{\mathfrak c\ {\rm off\ the\ diagonal}}
                       Z_{n;\mathfrak c}(F)\right)^2 .
 \end{split}
\]
In a class each side has its own fixed lists per label,
allowed to depend on the entire class and \(N\).
Each record has a target interval, vector and coefficient;
activation means the two intervals contain \(n\). The
absolute coefficients sum to at most \(L^C\tau(a)^C\)
per list, similarly on \(b\). List sizes are polynomial
in \(N\). In each coordinate the distinct possible record
sums on the full lists of that class lie in \([-CL,CL]\)
and are at least \(N^{-C}\) apart. Dimension and complexity
constants are fixed. Families of disjoint boxes may be
chosen separately at each target and class, with arbitrary
endpoint conventions.

**Theorem 1.** With [D], for every \(\epsilon>0\),
\[
                        {\cal V}(T+B)\ll_\epsilon N^{2+\epsilon}.
                                                                    \tag{2}
\]
The sign is plus: \(T\) subtracts the deleted integral.
For example the two unmarked, actual-amplitude-one
families of [E] (Note 67) each have uncorrected squared
sum at least \(N^{7/3}/L^8\) times a fixed positive
constant. Thus their first moments to the precision
in [E], (4), come entirely from \(-B\): the total first
moment error is \(O_\epsilon(N^{3/2+\epsilon})\) by
Cauchy. Formula (2) bounds a root mean square, not
every single target by its square root. It says nothing
here about the classes \((g,g,g)\) or general Vaughan
weights.

We write \(\lesssim\) for an upper bound allowing
\(O_\epsilon(N^\epsilon)\) for every \(\epsilon>0\);
\((q,G),[q,G]\) denote gcd and lcm.

## 2. Waves and the two local norms

Let \(Q^+=Q_{2N},\ \Gamma=\max_{N\le n\le2N}\gamma_n\),
and \(W^+\) be the enlarged arcs of radii \(\Gamma/q\)
through \(Q^+\), disjoint for large \(N\). For
\(G\le Q^+\), use fixed waves on \(1\le m\le2N\), restricting
the frequencies to an integer interval \(I\) as indicated:
\[
 S_I(\theta)=
   \sum_{\substack{a\sim A,\ G\mid a\\ ak\in I}}
            u_a\Lambda(k)e(ak\theta),\qquad
 K_q=\sum_{a\sim A,\ G\mid a}{u_a h_q(a)\over a},                 \tag{3}
\]
where \(a\sim A\) means \(A\le a<2A\),
\(N^{1/4}/2\le A\le2Y\), \(k\) is positive and
\(|u_a|\le L^C\tau(a)^C\). One may remove the powers
of one fixed prime from the long sum, leaving \(K_q\)
unchanged. Also allow as a wave
\[
   S_I(\theta)=\sum_{\substack{m\in I,\ G\mid m\\
                              m\ll A N^{1/16}}}
                 \xi_m e(m\theta),\qquad K_q=0,                 \tag{4}
\]
with \(|\xi_m|\le L^C\tau(m)^C\).
All intervals below are restricted to the frequency range.
For \(I=[u,v]\cap\mathbb Z\) with integer endpoints
put \(I^\circ=(u-1,v]\), empty for an empty interval.
Define at a reduced center
\[
 \begin{split}
 S_I(t/q+\beta)&=M_I(\beta)+E_I(t,q,\beta),\\
 M_I(\beta)&=K_q\int_{I^\circ}e(\beta x)\,dx,\qquad
                             |K_q|\lesssim 1/[q,G].
 \end{split}                                                      \tag{5}
\]
Dependence on \(q\) in \(M_I\) is implicit. To see the
bound, sum \((q,a)/a\) over multiples of \(G\), using
\(\sum_{b\mid q}b/[G,b]\le\tau(q)(q,G)/G\).
Both parts in (5) are additive on interval partitions.

Here and below \(\mathcal I\) can be any disjoint family
of integer intervals. Put \(b_G=(q,G)\) and
\(A_q=A b_G/G\). For \(q\le Q^+\) and \(1\le T_0\ll
YL^2/q\) we need the estimates
\[
 \begin{split}
 \sum_{t\bmod q}^*\int_{|\beta|\le T_0/N}
       \sum_{I\in\mathcal I}|E_I(t,q,\beta)|^2d\beta
        &\lesssim {A_q+q T_0\over G},\\
 \sum_{t\bmod q}^*\sum_{I\in\mathcal I}|E_I(t,q,\beta)|^2
        &\lesssim {N\over G}(A_q+q T_0)
                            \qquad(|\beta|\le T_0/N).
 \end{split}                                                      \tag{6}
\]
The constants in the range of \(T_0\) can be any fixed
ones. For \(T_0\ge1\), on any interval \(D\) where
\(T_0/N\le|\beta|\le 2T_0/N\), we also need
\[
  \sum_{t\bmod q}^*\sum_{I\in\mathcal I}
       \left|\int_D E_I(t,q,\beta){d\beta\over\beta}\right|^2
       \lesssim {N\over G T_0}(A_q+q) .                          \tag{7}
\]
Here \(T_0\ll YL^2/q\) as before. The extra factor
\(1/T_0\) at the upper physical endpoint will be important.

## 3. Proof of the local norms

For (4), put \(X_0=C_1 A N^{1/16}\) covering its support.
At fixed displacement the sum over numerators and
intervals of squared moduli is
\[
                \lesssim {X_0\over G}(X_0 b_G/G+q).
\]
Indeed open up the sum over all numerators. A residue
class modulo \(q\) contains at most \(1+X_0/[G,q]\)
such frequencies, and the intervals are disjoint.
The result is \(\lesssim N(A_q+q)/(GT_0)\) since
\(X_0^2 T_0\ll NA\) and \(X_0 T_0\ll N\).
This suffices for all three estimates.

For (3) split the physical frequencies into dyads
\([X,2X)\), intersecting every interval with the dyad.
A logarithmic loss in adding these pieces is harmless.
We first prove on each dyad
\[
 \begin{split}
 \sum_{t\bmod q}^*\sum_I |E_I(t,q,\beta)|^2
 &\lesssim {X\over G}\big(A_q+q(1+X|\beta|)\big)
                                  + q (A/G)^2,\\
 \sum_{t\bmod q}^*\int_{|\beta|\le R}
              \sum_I |E_I(t,q,\beta)|^2d\beta
 &\lesssim {1\over G}\big(A_q+q(1+XR)\big)
                                  + R q (A/G)^2                \tag{8}
 \end{split}
\]
for \(R\ll YL^2/(Nq)\) and \(|\beta|\le R\).
For \(X\ge2\) the same bounds hold with multiplier \(X/m\)
on the wave on this dyad and \(X/x\) on its real model.

Here are details of the uniformity in (8). First pass
from \(I^\circ\) to the outer half-integer intervals
\(\widetilde I\) in the real model. The resulting squared
cost at fixed displacement is \(\lesssim qX/G^2\)
by (5) and the number of intervals. This is allowed
on both lines, integrating in the second.
Split \(k\) into dyads of scale \(P\). The real model
per label over \(\widetilde I\) is now the integral in
\(k\), after \(x=ak\), on the union of the outer
half-integer long dyads. The omitted segment below
\(k=1/2\) costs \(\lesssim A/G\) in the sum of absolute
values over \(I\) at fixed numerator. The same bound
applies to removing powers of a fixed prime. Thus these
costs fit the last terms of (8). Only dyads with
\(AP\asymp X\) meet the support, up to absolute factors.
If \(X<A/8\), use just the omitted-segment estimate;
at \(X=1\) the multiplier assertion is not needed.
Long dyads may always be cut at \(2N\).

Write \(a=Ga'\), scale the angle by \(G\) and use
\(s=q/b_G\) for the new denominator. The reduced numerator
map has multiplicity at most \(b_G\). On one long dyad
use the all-numerator proof of [S] (Note 64r1), Section 2,
at scales \(A'=A/G,\ P,\ X'\asymp X/G\), with
ambient parameter \(M=C_2\lceil N/G\rceil\) for a fixed
sufficiently large integer \(C_2\). If nonempty,
\(A'\ge1/2\); the proof needs no lower power restriction
on \(A'\). Factor off the fixed power of \(\tau(G)\)
in the coefficients. The reduced principal coefficient is
\(h_q(a)\), as \(s/(s,a')=q/(q,a)\).
For clarity, the unit-character error in that proof at
each displacement, summed in square over the \(s\)
numerators, is
\[
      \lesssim X'\big(A'+s(1+X'G|\beta|)\big);
\]
its integral over rescaled displacements of radius \(GR\)
is \(\lesssim A'+s(1+X'GR)\). These are exactly the
estimates following [S], (10): orthogonality of the
additive supports, the hybrid second moment of the short
polynomial, and the square-root long error from [S], (8).
They hold uniformly also with an extra twist \(m^{iv}\)
on the physical frequency, \(|v|\le (2N)^8\), and \(x^{iv}\)
on the real model. Indeed this only twists the short
coefficients and shifts the long Mellin height by \(v\);
together with the phase inversion truncated at \((2M)^{12}\)
the height is within \((2M)^{30}\), since \(M\gg N^{2/3}\).
The only use of \(P\ge A'\) in [S], (7), is to absorb
the omitted nonunits. Here keep that cost separately:
prime powers with base dividing \(s\) cost
\(\lesssim A/G\) over the disjoint pieces at each
numerator, giving the last terms of (8) even for \(P<A'\).
Very short bounded \(P\) may likewise be treated trivially,
including the real integrals.

We spell out why the same estimates apply **after** taking
the vector of disjoint intervals, including in the
integrated bound. In the log physical coordinate let
\(h_I\) be the indicator of \(\log\widetilde I\), smoothed
by a fixed unit-mass bump at radius \((2N)^{-3}\). It may
also include the multiplier \(X/x\), inserted **after**
smoothing via a fixed smooth cutoff in \(\log(x/X)\)
equal to \(X/x\) on the support. This leaves lattice
values as desired. For the real integral the smoothing
error is negligible: each half-integer boundary changes
a physical length \(O(N^{-2})\), and there are \(O(N)\)
boundaries. For any \(z_I\) of squared sum one,
on each band \(\mathcal H\), either \(|v|\le1\) with
\(H=1\) or \(H\le |v|\le2H,\ H\ge1\) dyadic, one has
\[
           \int_{\mathcal H}\left|\sum_I z_I\widehat h_I(v)
                                  \right|^2 dv \ll H^{-1}.       \tag{9}
\]
Use Plancherel and a first difference at step \(1/H\).
Before smoothing at most two differences overlap at
a point, each on length at most \(2/H\), and the
undifferenced squared norm is bounded on the fixed log
dyad. Smoothing is a contraction; the smooth multiplier
costs only an absolute constant by its derivative bound.
For the low band use just the undifferenced norm.
The tail beyond \((2N)^8\) is negligible to any fixed
power by smoothness, also after adding \(O(N)\) intervals.

Inverting the cutoff against the single twisted error
\(F(v;t,\beta)\) on the two dyads, (9) and Cauchy bound
the sum of squares over the intervals for one band by
\[
                  \ll H^{-1}\int_{\mathcal H}
                                   |F(v;t,\beta)|^2dv .
\]
Here one dualizes at each numerator and displacement
before summing or integrating those variables. Thus the
possible dependence of the maximizing dual vector on
them introduces no loss. The single-twist bounds above
apply by Fubini. This recovers the same estimates up
to logarithms. Multiplying the pointwise estimate by
\(b_G\), and the integrated one by \(b_G/G\) for the
Jacobian, gives (8).

The two lines of (6) now follow since \(X\ll N\)
and \(A^2\ll N\). For (7) use (8) on one dyad. Direct
integration with \(d\beta/\beta\), or integration by
parts once when \(XT_0>N\), gives a squared cost
\[
 \lesssim
  \min\left(1,{N^2\over X^2T_0^2}\right)
    \left\{{X\over G}\big(A_q+q(1+XT_0/N)\big)
                                      +q(A/G)^2\right\}.         \tag{10}
\]
Indeed the antiderivative of the error is the same
error with the indicated reciprocal multiplier divided
by \(2\pi i X\); use Minkowski also for the integral
against the differentiated \(1/\beta\). The first part
of (10) is \(\lesssim N(A_q+q)/(GT_0)\) in both cases,
and \(A^2 T_0\lesssim N\) absorbs the last part. This
proves (7).

## 4. Outside a complete translate family

Use a second wave with divisor \(H\) and primed notation.
Write \(S_n,M_n,E_n\) for the prefix \(I=[1,n]\) of
the first wave and similarly on the second side. In
particular
\[
           M'_n(\beta)=K'_q\int_0^n e(\beta x)\,dx.
\]
Suppose \(w\mid G\) or \(w\mid H\), \(w\ge1\).
Let \(\Omega_w\) be the union at reduced centers \(t/q\)
with \([q,w]\le Y/4\) of the arcs of radius
\(Y/(4N[q,w])\). These disjoint arcs are contained in
every \(W_n\). Use \(V_n=W_n\setminus\Omega_w\).
On \(V_n\),
\[
              [q,w](1+N|\beta|)\ge Y/4.                         \tag{11}
\]
For fixed waves as above we claim
\[
 \sum_{n=N}^{2N}\left|\int_{V_n}e(-n\theta)
             (S_n S'_n-M_n M'_n)\,d\theta\right|^2
                           \lesssim {N^2\over GH}.               \tag{12}
\]
The models on the circle here and below use the
unique arc of \(W^+\) containing the point.

Recall the moving-mask argument of [T], Section 4.
The two tests \(q\le Q_n,\ q|\beta|\le\gamma_n\)
are prefixes in two ranked lists, the second comparing
to the \(O(N)\) possible values of the parameter.
Each prefix splits into \(O(L)\) binary levels selecting
at most one indicator from a disjoint family per level.
Multiplying by any fixed restrictions, including deletion
of \(\Omega_w\), preserves this property. The physical
prefixes likewise select intervals from disjoint
families; model additivity in (5) matters here.

For \(E_n E'_n\), use Bessel at fixed levels for
the masks and physical prefixes on the subsets of
targets making each selection. After summation over
these choices, the cost is at most
\[
        \int_{W^+}\sum_I |E_I|^2\sum_{I'}|E'_{I'}|^2 .
\]
For the first sum at each point use the pointwise line
of (6) with \(T_0=1+N\Gamma/q\), bounding by
\(\lesssim N^{4/3}/G\). For the integral of the second
sum use the integrated line of (6) with the same choice
and sum over \(q\le Q^+\), obtaining
\(\lesssim Y^2/H\). This gives (12) for this term.

For \(E_n M'_n\) split into dyads
\(q\sim D_0,\ T_0\le N|\beta|\le 2T_0\) with \(T_0\ge1\),
and also the low band \(N|\beta|\le1\) with \(T_0=1\).
Endpoint conventions on null sets do not matter.
Write \(\ell=[q,H]\). Only
\[
                D_0 T_0\ll YL^2,\qquad [q,w]T_0\gg Y             \tag{13}
\]
need be used. We show a squared cost per such pair
of dyads
\[
          \lesssim {N^2\over G}
             \sum_{q\ {\rm used}}{A_q+qT_0\over\ell^2 T_0}.
                                                                    \tag{14}
\]
The sum is \(\lesssim 1/H\). For its \(q\)-term use
\[
         \sum_{q\le Q^+}{q\over [q,H]^2}\lesssim 1/H
\]
by divisor summation. If \(w\mid G\), then
\([q,G]T_0\gg Y\), so \(A_q\ll qT_0\).
If \(w\mid H\), then \(\ell T_0\gg Y\), so
\(A_q/(\ell^2T_0)\ll1/\ell\), and
\(\sum_{q\le Q^+}1/[q,H]\lesssim1/H\) by the same
argument. This will also handle the reverse product.

On the low band expand the integral in \(M'_n\) by
the exponential series as \(N\) times a sum of separated
bounded normalized powers of \(n/(2N)\) and \(N\beta\)
with bounded absolute coefficient mass. Thus Bessel,
using masks and \(E_n\) prefixes as above, gives
(14) by the integrated line of (6) and (5).
On the other bands use
\[
              M'_n=K'_q{e(n\beta)-1\over 2\pi i\beta}.
\]
For the \(-1\) term Bessel again gives (14), in fact
with \(T_0^2\) in its denominator. The \(e(n\beta)\)
term cannot use this argument: its target phase is
now just \(e(-nt/q)\).

## 5. The upper endpoint without a loss in scale

Fix a non-low band and one sign of \(\beta\).
Divide the targets into successive blocks of length
at most \(Z_0=\lceil N/T_0\rceil\), cutting also at
changes of the base-two logarithm floor. This needs
\(O(T_0)\) blocks. On a block fix a representative
\(\gamma_*\) from that block. For \(q\) in the dyad
we bound the change of the upper radial endpoint,
\[
     {N|\gamma_n-\gamma_*|\over q}
          \ll L^2\left({Y\over qT_0}+{1\over q}\right).           \tag{15}
\]
This follows from the variation of \(n^{1/3}/n\) and
the \(O(1)\) rounding of \(Q_n\). In using (15) we
need only consider \(q\) for which the actual and
frozen radial tests on the band can differ at some
target in the block. In this case \(qT_0\gg Y\):
the two radii are both \(\gg Y/(Nq)\), so the band
must reach that size. Thus the left side is \(O(L^2)\)
for all relevant changes. This qualification avoids
a loss in the innermost bands.

For fixed coefficients \(b_{qt}\) the elementary dual
large sieve on the block \(\mathcal J\) gives
\[
 \sum_{n\in\mathcal J}
       \left|\sum_{q,t}^* b_{qt} e(-nt/q)\right|^2
                          \lesssim Z_0\sum_{q,t}^*|b_{qt}|^2.    \tag{16}
\]
Indeed the fractions have spacing \(\gg D_0^{-2}\),
so row sums after opening the square are
\(O(Z_0+D_0^2 L)\) by geometric summation. Here
\(D_0^2 T_0\ll Y^2L^2\ll N\).
One can restrict to any subset of the targets, use
the moving prefix \(q\le Q_n\), and select a physical
interval \(I\) at a fixed binary level in \(E_n\),
summing the squared right side over \(I\). For the
denominator prefix use its binary levels as before;
denominator sublists at one level are disjoint.
The subsets selecting each fixed physical interval
and denominator sublist lie in \(\mathcal J\), and the
bound (16) on the whole block gives their bound.

First freeze the radial test to \(q|\beta|\le\gamma_*\).
The remaining displacement set \(D_q\) on this signed
band is an interval depending on \(q\), not the numerator
or the target: the restriction from \(\Omega_w\) is a
fixed lower cut. Use (16) with coefficients
\[
         {K'_q\over 2\pi i}\int_{D_q}
                           E_I(t,q,\beta){d\beta\over\beta}.
\]
By (7), (5) and \(O(T_0 Z_0)=O(N)\), this gives total
squared cost over the blocks at most
\[
           \lesssim {N^2\over G}
                \sum_{q\ {\rm used}}{A_q+q\over\ell^2 T_0},
\]
sufficient for (14).

For the difference from the frozen test take
\(u=N(|\beta|-\gamma_*/q)\) on the portion where it
can differ. By (15) we need \(|u|\le C_3 L^2\) only.
At fixed \(u\), \(\beta=\pm(\gamma_*/q+u/N)\)
with all band, sign and fixed lower cuts imposed,
and the additional target test is the difference
\[
               {\bf1}_{u q\le N(\gamma_n-\gamma_*)}
                                  -{\bf1}_{u\le0}.
\]
This too splits by binary levels of a denominator
prefix or suffix, reversing the order if \(u<0\).
Intersect with the \(Q_n\) prefix: at fixed levels
the sublists remain disjoint. Apply (16) at fixed
\(u\) and then Minkowski for the integration in
\(u\), costing only logarithms. The factor from
\(d\beta/\beta\) is bounded in modulus by \(1/T_0\)
against \(du\). The pointwise line of (6) now bounds
the total squared cost by
\[
           \lesssim {N^2\over G}
               \sum_{q\ {\rm used}}{A_q+qT_0\over\ell^2 T_0^2}.
\]
For both steps we discard denominators with no possible
intersection of the fixed band with \(W^+\setminus\Omega_w\),
so (13) still holds. This proves (14) and hence (12).

## 6. Translation cancellation and the exact classes

The region \(\Omega_w\) is invariant under shifts by
\(j/w\). In fact the lcm of \(w\) with the reduced
denominator of the center is unchanged by these shifts.
Its radius and the signed displacement are unchanged.
For a label \(a\) with \(w\mid a\) the multiplier
\(h_q(a)\) is also unchanged: it depends just on the
reduced denominator of \(at/q\).

First take a common divisor \(w\mid G,H\) with
\(w\nmid n\). The product of the two waves and the
product of their models on \(\Omega_w\) are invariant
under the shifts, whereas the target phase averages
to zero. The integral over \(\Omega_w\) of their
difference times the phase is zero. Also the full
circle coefficient is zero. Thus (12) gives the
desired error estimate for these divisibilities,
restricted to targets with \(w\nmid n\).

There is a second case. Suppose for some prime \(p\)
and positive integer \(\nu\) we have \(w=p^\nu\mid G,n\)
and every right label \(b\) satisfies \(v_p(b)=\nu-1\).
Use no powers of \(p\) on the right in the long sum.
The same restriction is made in its lower-cut correction,
so all right physical frequencies are nonmultiples of
\(w\). Consequently the full circle coefficient vanishes.
The phase and left wave or model are invariant under the
shifts on \(\Omega_w\), but the right wave averages
to zero. So does its model. Indeed multiplying a shifted
center by \(b\) adds each multiple of \(1/p\) equally
often modulo one. If its original reduced denominator
is divisible by \(p^2\), every multiplier is zero.
Otherwise the prime-to-\(p\) part is unchanged, and
the local multiplier takes value one with proportion
\(1/p\) and \(-1/(p-1)\) otherwise, of average zero.
Thus (12) again gives the required estimate.

Powers removed in this second case can be restored at
small cost. With label dyad \(B_1\) on the right, the
sum of absolute coefficients in the power wave is
\(\lesssim B_1/H\), also for any of its bounded
lower-cut corrections. Keep the original \(T\) integral
for this difference and do not change the model.
The moving complement of \(W_n\) admits the same
binary levels as in Section 4, using the fixed exterior
of \(W^+\), then the upper denominator suffix and the
remaining upper radial suffix inside. By Bessel as in
Section 4, and Parseval over disjoint physical intervals
on the left, the squared cost is
\[
             \lesssim (B_1/H)^2 N/G\lesssim N^2/(GH).            \tag{17}
\]
Here the vector of right interval waves has norm at
most the sum of absolute coefficients. This argument
does not remove all higher prime powers, only powers
of the particular \(p\).

We detail the assembly to specify the uniformity in
(2). First consider \(r\nmid n\). As in [T], (17),
expand the three exact tests with
\[
      r\mid w\mid a,b,\qquad d\mid g\mid a,n,\qquad
           e_0\mid h\mid b,n,
      \qquad \text{coefficient }\mu(w/r)\mu(g/d)\mu(h/e_0).
\]
Set \(G=[w,g],H=[w,h]\), discarding empty cases so
\(G,H\le Q^+\). For fixed indices both labels are
multiples of \(w\) and \(w\nmid n\). Apply the first
translation argument.

Here is how the expression \(T+B\) arises with fixed
waves. In a class first replace the box test by a
common twist \(\exp(iu\cdot(x_i+y_j))\) and sum
over label dyads. Separate activation intervals,
label bounds and other target comparisons by ranks
as in [T], Section 5. Each comparison of polynomial
lists is an interval test on rank differences with
ties ordered for the comparison. Its discrete Fourier
expansion on a cycle longer than twice the rank range
has coefficient mass \(O(L)\) by geometric summation.
Use (3) for \(k\ge1\), subtracting \(k\le U_n\) by
this separation after imposing \(m\le2A U_{2N}\).
These short waves are of type (4), with zero model.
On each separated term the waves are fixed up to
bounded target multipliers and the physical prefixes;
the label restrictions under consideration are made
before collecting the coefficients. For a wave pair
the product of the two models integrates on \(W_n\)
with the target phase to precisely the corresponding
piece of \(B\): indeed
\[
            e(-n\beta)\left(\int_0^n e(\beta x)\,dx\right)^2
                    ={\sin^2(\pi n\beta)\over(\pi\beta)^2},
\]
and the center sum gives \(c_q(n)\). There is no model
on the compact corrections. As the full circle term
vanishes in the cases just proved, the desired \(T+B\)
is the negative of the integrated difference in (12),
up to (17) where powers were removed.

Pass to disjoint families by [P], (20), exactly as
in [T], Section 5. For a fixed set of indices the
dual coefficients on the assigned boxes have **one**
normalization \(\sum_{n,B}|z_{n,B}|^2=1\). After nearest
cell extension and smoothing, [P], (20), bounds the
integral of the \(\ell^2_n\) norm of their Fourier
transforms by a fixed power of \(L\). Apply Cauchy
in \(n\) at each common twist and integrate. Thus
(12) and (17) transfer to the squared sums over the
disjoint boxes at the same power, without a factor
counting boxes. The estimates are uniform in the
chosen families; there are only finitely many grid
assignments at any target.

For fixed \(w\) Cauchy at each target costs at most
\(\tau(w)\tau(n)^4\) choices in the three-test expansion,
including the classes. Sum the squared bounds over
the possible choices to obtain
\[
         \lesssim N^2\sum_{g,h\le Q^+}
              {\tau(w)\tau(g)\tau(h)\over [w,g][w,h]}
                                  \lesssim N^2/w^2.
\]
Here \(\sum_{g\le Q^+}1/[w,g]\lesssim1/w\).
Take square roots before adding the \(w\)'s.
This proves (2) restricted to \(r\nmid n\).

For \(r\mid n\) necessarily \(r=(d,e_0)\), and the
off-diagonal test is exactly \(d\ne e_0\).
Remove the common-gcd restriction from each such
class using its original lists; subtract all \(r'\nmid n\)
with the same two target gcds and the copied lists.
This last sum is covered by the result just proved,
as in [T], Section 5. The lists can be emptied on
labels missing required divisibilities.

For the remaining two-test terms fix \(d\ne e_0\).
After exchange choose \(p\) with
\(\nu=1+v_p(e_0)\le v_p(d)\), by a fixed rule.
The right labels necessarily have \(v_p(b)=\nu-1\),
as \(p^\nu\mid n\). Retain this restriction explicitly
before inverting the two exact gcds with \(d\mid g\mid n\),
\(e_0\mid h\mid n\), \(g\mid a,\ h\mid b\).
Use the second translation case and (17) with \(G=g,H=h\);
the prime and valuation condition are fixed throughout
each inversion. The lower-cut comparison on the right
is made after the removal of the powers, so (4)
retains the asserted nonmultiples; the restoration
term keeps only those powers. Cauchy now costs at
most \(\tau(n)^4\) choices per target, and the total
squared cost is
\[
               \lesssim N^2\sum_{g,h\le Q^+}
                         {\tau(g)\tau(h)\over gh}
                            \lesssim N^2.
\]
This completes the proof.

## 7. Inputs and distinctions

* [S] Note 64, revision 1, *A scale-weighted mean
  square for the signed B22 integrals*, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f.
  We use its Section 2 with the nonunit cost kept
  explicitly. [D] is the external primitive Dirichlet
  critical-line theorem including conductor one in
  OpenAI family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1, as in [S].
  This is an input, not a new local rebuild.
* [P] Note 65, *Divisor classes of the target in the two
  signed B22 integrals*, SHA-256
  692ace5a107330c81b0bd01f29f0d8c0da30cfeca7f6e4de4fae1df073820897,
  for the disjoint-box Fourier estimate. [T] Note 66,
  *Three simultaneous gcd tests in the signed B22 integrals*,
  SHA-256
  2e624ec8f7d442bfc77013b2063e5cd583de6969ba33e1a657294934907118f5,
  gives the uncorrected squared upper exponent \(7/3\).
* [E] Note 67, *The off-diagonal exponent is sharp for
  the original B22 arcs*, SHA-256
  ed26af65f9dfc36a3ab3e6c05bb86464e0620c6dadd7d3cced4107121ac42370,
  identifies its endpoint obstruction on explicit sublists.
  The finite expression in (1) retains the actual radii.
  Replacing its radial integrals by \(n\) and extending the
  denominator sum to infinity would give zero off the
  diagonal by [T], (13), (16), and their local cancellations.

The estimate is for this corrected off-diagonal integral.
It is not an estimate of exponent two on the ordinary
binary Goldbach error or the full signed B22 sum.

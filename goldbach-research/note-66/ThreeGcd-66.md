# Three simultaneous gcd tests in the signed B22 integrals

**Research note 66.** 15 December 2026 UTC. AI-assisted paper draft.

The third gcd, between the two short labels, can be resolved
without losing the unequal-class exponent \(7/3\) in the
mean square. The pointwise cost of the unequal classes with
two von Mangoldt weights is at most \(n^{5/6+o(1)}\).
The same pointwise bound holds for either long weight on
each side when the common gcd does not divide the target.
We use the external primitive Dirichlet critical-line theorem
[D]. The case of three equal gcds includes the unresolved
unit class.

## 1. The precise bounds

Use [P] (Note 65), Section 1, with the following refinement.
Thus \(N\le n\le2N\) are integers, \(L=1+\log N\),
\(Y=N^{1/3}\). Put \(Q_n=\lfloor n^{1/3}\rfloor\),
\(U_n=\lfloor n^{1/16}\rfloor\),
\(P_n=U_n\lfloor n^{111/256}\rfloor\),
\(d_{n,a}=\lfloor\sqrt{P_n/a}\rfloor\).
For \(n^{1/4}<a,b\le Q_n\) retain exactly the kernel
\[
 T_n(a,b)=\int_{\mathbb T}J_n(\theta)e(-n\theta)
   \sum_{\substack{k>U_n\\ ak\le n}}R_n(a,k)e(ak\theta)
   \sum_{\substack{l>U_n\\ bl\le n}}R'_n(b,l)e(bl\theta)\,d\theta.
                                                                    \tag{1}
\]
Each long weight independently is \(\Lambda\) or the
Dirichlet convolution
\(\mu_{>d_{n,a}}*\Lambda_{>d_{n,a}}*{\bf1}\) with the
appropriate label. As usual \(e(t)=\exp(2\pi it)\);
circle measure has mass one. Write \(J_n=1-{\bf1}_{W_n}\),
where \(W_n\) is the union at reduced \(t/q\), \(q\le Q_n\),
of the arcs of radii \(\gamma_n/q\) with
\(\gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n\).
In particular the zero offset in (1) is included.

For a class \(\mathfrak c=(r,d,e_0)\) require
\[
                r=(a,b),\qquad d=(a,n),\qquad e_0=(b,n).
\]
Call it off the diagonal if the three numbers are not all
equal. The notation \((a,b),[a,b]\) in arithmetic
expressions means gcd and lcm, respectively. For each
class use its own records as in [P], independently on each
side, allowing dependence on the **entire** class. They
may also depend on \(N\). That is, for each label the
list consists of target intervals, vectors \(x_i\) and
coefficients \(u_i\), with
\(\sum_i|u_i|\le L^C\tau(a)^C\), and similarly \(y_j,v_j\)
on the right. There are polynomially many records and
the dimension is fixed. In each coordinate distinct
possible sums of record coordinates for this class lie
in \([-CL,CL]\) and are at least \(N^{-C}\) apart.
Require this for the full lists; lists outside the
necessary label divisibilities can be empty.
Complexity constants are fixed uniformly. Define
\[
 \begin{split}
 Z_{n;\mathfrak c}&=\sup_{\mathcal B}
       \left(\sum_{B\in\mathcal B}
       \left|\sum_{a,b\ \text{in class}}T_n(a,b)
       \sum_{\substack{i,j\ {\rm active\ at}\ n\\x_i+y_j\in B}}
                         u_i v_j\right|^2\right)^{1/2},\\
 {\cal M}(\mathcal C)&=\sum_{n=N}^{2N}
            \left(\sum_{\mathfrak c\in\mathcal C}Z_{n;\mathfrak c}\right)^2 .
 \end{split}
\]
The inner lists are on \(a,b\); both record intervals
must contain \(n\). Use arbitrary finite families of
pairwise disjoint boxes including arbitrary endpoint
conventions, chosen separately for each \(n,\mathfrak c\).
The restriction \(\mathcal C\) may depend on \(n\).
Use \(\preceq\) for a bound allowing \(O(L^C)\)
and \(\lesssim\) for one allowing \(O_\epsilon(N^\epsilon)\)
for every \(\epsilon>0\).

**Theorem 1.** With [D],
\[
         {\cal M}({\rm off\ the\ diagonal})\lesssim N^{7/3}.      \tag{2}
\]
All the estimates in [P], (3)–(4), also hold in this
refinement. Explicitly, on fixed label dyads of scales
\(A,B_1\), for every \(\epsilon>0\),
\[
 \begin{split}
 {\cal M}({\rm all})&\ll_\epsilon
        L^C N^{5/2}(AB_1)^{-1/4}+N^{7/3+\epsilon},\\
 {\cal M}([r,d,e_0]\ge X)&\lesssim
        N^{5/2}X^{-1}(AB_1)^{-1/4}+N^{7/3}\qquad (X\ge1).
 \end{split}                                                     \tag{3}
\]
Without dyadic restrictions, if active label pairs in the
boxes satisfy
\(\max(a,b)>\exp((1+\log n)^{3/50})\min(a,b)\), then
\[
        {\cal M}({\rm all})\preceq N^{19/8}\exp(-L^{3/50}/4).      \tag{4}
\]
In particular this includes the clipping and marking
applications in [P], Section 7.

**Theorem 2.** With [D], at each target,
\[
 \begin{split}
  \sum_{\mathfrak c:\ r\nmid n}Z_{n;\mathfrak c}
      &\lesssim N^{5/6},\\
  \sum_{\mathfrak c\ {\rm off\ the\ diagonal}}Z_{n;\mathfrak c}
      &\lesssim N^{5/6}\qquad(\Lambda,\Lambda),\\
  \sum_{\mathfrak c\ {\rm off\ the\ diagonal}}Z_{n;\mathfrak c}
      &\lesssim N^{255/256}\qquad(\text{any choices}).
 \end{split}                                                     \tag{5}
\]
Here the lists themselves may be chosen anew at the target.
The second bound is not asserted for general Vaughan weights.
None of the estimates in (2) or (5) bounds the diagonal,
in particular \((1,1,1)\). The new issue for (2) is summing
over \(r\nmid n\): there can be far more than divisor-many
such integers. Neither (5) nor the analogous pointwise
reduction in Note 52 gives (2) by summing squares.

## 2. Linear major-arc models

Let \(W^+\) have the same construction as \(W_n\) using
\(Q^+=Q_{2N}\) and \(\Gamma=\max_{N\le n\le2N}\gamma_n\).
It has disjoint arcs for large \(N\), total length
\(\preceq N^{-1/3}\), with the center 0 counted once on
the circle. We write \(\theta=t/q+\beta\) with
\((t,q)=1,\ |\beta|\le\Gamma/q\) on it. Use [P], (5)–(6),
with a positive divisor \(G\ll Y\). Put \(F_0=P_{2N}\ll
N^{127/256}\). The wave \(S\), with positive frequencies
\(m\le 2N\), is any one of
\[
 \begin{split}
 &\sum_{\substack{a\sim A,\ G\mid a\\k\in I'\subset[P,2P)\\
                       ak\in K}} u_a\Lambda(k)e(ak\theta),\\
 &\sum_{\substack{f\le F_0,\ G\mid f\\fj\in K}}
                       \xi_f b(j)e(fj\theta),\qquad b(j)=1\ \text{or}\ \log j,\\
 &\sum_{\substack{m\ll F_0,\ G\mid m\\m\in K}}
                       \xi_m e(m\theta).
 \end{split}                                                     \tag{6}
\]
All variables in sums are positive integers. Here \(a\sim A\)
means \(A\le a<2A\), \(N^{1/4}/2\le A\le2Y,\ AP\le2N\);
\(I',K\) are intervals of integers, \(K\subset[1,2N]\).
The coefficients are bounded by a fixed power of the
divisor function times a fixed power of \(L\). Also allow
an extra frequency interval \(I\), writing \(S_I\) for
the restriction to \(m\in I\). Let \(\widetilde H\) denote
the extension of any nonempty integer interval to its two
outer half-integers (the empty interval stays empty).
Use the continuous models \(M_{q,I}(\beta)\), in order,
\[
 \begin{split}
 &\sum_{a\sim A,\ G\mid a}u_a\,
       {\mu(q/(a,q))\over\varphi(q/(a,q))}
       \int_{\substack{x\in\widetilde I'\\ ax\in\widetilde{K\cap I}}}
                                      e(\beta ax)\,dx,\\
 &\sum_{f\le F_0,\ [G,q]\mid f}{\xi_f\over f}
       \int_{\widetilde{K\cap I}} b(z/f)e(\beta z)\,dz,\qquad 0 .
 \end{split}                                                     \tag{7}
\]
These are additive on partitions of frequency intervals. For
all \(q\ge1\), \(\beta\in\mathbb R\) and fixed \(\delta>0\),
\[
 |M_{q,I}(\beta)|\ll_\delta
  (qN)^\delta {N(q,G)\over Gq(1+N|\beta|)}.                       \tag{8}
\]
This even bounds the sum of the moduli of the individual
label or modulus contributions. Indeed use bounded variation
on the integral after changing variable to \(z=ax\) on
the first line; the first label sum is then bounded using
\[
 \sum_{a\sim A,\ G\mid a}{(a,q)\over a}
    \ll\sum_{d\mid q}{d\over [d,G]}
    \le\tau(q)(q,G)/G.
\]
On the second line use the harmonic sum over multiples of
\([G,q]\); the variation of \(\log(z/f)\) on this range
is \(O(L)\).

On \(W^+\) use the corresponding arc model \(M_I\) and
put \(E_I=S_I-M_I\). These parts need not agree with the
nonlinear split in [P]. The following estimates will be
used:
\[
 \begin{split}
 \int_{W^+}|E_I|^2&\lesssim N^{2/3}/G,\\
 \sup_{\theta\in W^+}\sum_{I\in\mathcal I}|E_I(\theta)|^2
                              &\lesssim N^{4/3}/G,\\
 \int_{W^+}\sum_{I\in\mathcal I}(|S_I|^2+|M_I|^2)
                              &\lesssim N/G .
 \end{split}                                                     \tag{9}
\]
The family \(\mathcal I\) on the last two lines consists
of arbitrary disjoint integer intervals of one common
length, as used for binary partitions; we may discard
intervals missing \([1,2N]\) and assume length \(O(N)\).
The last estimate follows from the second by the measure
of \(W^+\) and Parseval on disjoint frequencies: the
coefficient at \(m\) is divisor bounded up to fixed powers
and logs, and vanishes unless \(G\mid m\).

We first prove the first two estimates for the von Mangoldt
wave. Rescale \(a=Ga'\), \(N'=\lceil N/G\rceil\),
\(A'=A/G\) and \(\theta'=G\theta\), as in [P], Section 2.
For nonempty waves \(A'\ge1/2\). When \(P\ge A'\),
apply [S] (Note 64r1), (7), at this scale, with the fixed
factor \(\tau(G)^C\) removed from the coefficient bound.
The proof of that local estimate only needs \(P\ge A'\)
and \(A'P\le2N'\). The model used there, after rescaling,
has precisely the coefficient in (7): reduction of \(Gt/q\)
gives denominator \(s=q/(q,G)\), and
\(s/(s,a')=q/(q,a)\).
The model may use the indicated original half-integer
boundaries: in the proof of [S], (7), smooth the cutoff of
\(\log(Ga'k)\) at width \((2N)^{-3}\) in that variable.
This changes no integer value. On returning to the integral
the change from the hard model is \(O(N^{-2})\) per label
up to divisor powers and logs, by the lengths of the
boundary strips in the physical variable.

For fixed \(q\) the map on numerators has multiplicity
at most \(b_0=(q,G)\); the rescaled Jacobian in the
integral is \(1/G\). Applying the integrated all-numerator
estimate costs
\[
 \lesssim {b_0\over G}
       \left(A/G+s(1+N'G\Gamma/q)\right)
                  \lesssim Y/G.
\]
Sum over \(q\le Q^+\). The pointwise estimate on each such
arc costs
\[
   \lesssim N'\big(A/G+s(1+N'G|\beta|)\big)
                                    \lesssim N^{4/3}/G
\]
in squared modulus. It also gives the second line of (9)
by duality, as follows. Use arbitrary coefficients \(z_I\)
of squared sum one, and the resulting single sum of
interval cutoffs on the log frequency axis, smoothed as
above. Its Fourier mass is \(\preceq1\): the squared
\(L^2\) norm before smoothing is \(O(L)\), and the
squared norm of a first difference at step \(h>0\) is
\(O(h)\), since at most two interval differences overlap
at a point and each costs at most \(2h\) in measure.
Use Plancherel on dyadic frequency bands at steps inverse
to the band scale, and rapid decay past \((2N)^3\).
This is the one-dimensional version of [P], (20).
The unsmoothing error on real intervals is still negligible
even multiplied by \(O(N)\) endpoints and summed over labels.
In the proof of [S], (7), only this Fourier mass and the
range of the twists are needed for the physical cutoff.
One may truncate this extra twist at \((2N)^8\) with
arbitrarily small power error, well inside \((2N')^{30}\)
in [S], (8), including the other twist of size at most
\((2N')^{12}\). Thus the pointwise bound applies to
\(\sum_I z_I E_I\).

If \(P<A'\), put \(X=AP\ll N^{2/3}/G\). The sum of
absolute coefficients over disjoint intervals of either
the wave or its real models is \(\lesssim X/G\), enough
pointwise. The integrated bound follows by Parseval for
\(S_I\); for \(M_I\) use (8) with \(X\) in the numerator
and in place of \(N\) in \(1+N|\beta|\), by the same
proof. Indeed
\[
 \int_{W^+}|M_I|^2
     \lesssim {X\over G^2}\sum_{q\le Q^+}{(q,G)^2\over q}
     \lesssim X/G ,
\]
by expanding over divisors of \(G\).

The compact last wave of (6) satisfies (9) directly by
Parseval and the sum of absolute coefficients. For the
middle wave the first estimate follows from
\[
       |E_I|\lesssim F_0/G + q/(q,G) \lesssim \sqrt{N/G}
                          \quad(\theta\in W^+).
\]
For \(q\nmid f\), bound the progression by
\(O(L)/\|tf/q\|\), where the norm is distance to an integer,
since \(F_0\Gamma=o(1)\). Sum by periods \(q/(q,G)\)
on multiples of \(G\). For \(q\mid f\) the discrepancy
from its integral costs \(O(L)\) per modulus by the
geometric sum and partial summation: \(f|\beta|=o(1)\).
Here and below the unweighted sum versus integral error
on an interval is \(O(1)\) for frequency of absolute value
at most \(1/2\), by subtracting the two geometric
antiderivatives and allowing for two endpoints. The log
weight is of size and variation \(O(L)\) on the intervals
in (7). Finally use the measure of \(W^+\).

## 3. Vector estimate on the progression waves

It remains to prove the middle line of (9) for the middle
wave of (6). Use
\[
  {\bf1}_{f\mid m}=f^{-1}\sum_{v\bmod f} e(vm/f)
\]
and split \(\log(m/f)\) into two terms. Grouping distinct
reduced fractions \(\alpha=v/d\) on the circle, \(d\le F_0\),
reduces to waves of the form
\[
 \sum_{m\in K\cap I} b_0(m)
         \sum_\alpha z_\alpha e((\theta+\alpha)m),\qquad
       |z_\alpha|\lesssim [d,G]^{-1},\quad b_0(m)=1\ \text{or}\ \log m .
                                                                    \tag{10}
\]
Indeed the modulus sum defining \(z_\alpha\) runs over
multiples of \([d,G]\) with reciprocal weight, up to
divisor powers and logs. The resonant fraction
\(\alpha=-t/q\), when present, gives the discrete model:
its continuous version is exactly (7) on combining
the two terms. The discrete to continuous error is
\(\lesssim [q,G]^{-1}\) per interval by the same geometric
antiderivative argument, now in \(m\). Its squared sum is
\(\lesssim N/G^2\).

For all other fractions
\[
      \|\theta+\alpha\|\asymp\|t/q+\alpha\|
                           \ge 1/(qd),
\]
up to a fixed factor on the left, since \(F_0\Gamma=o(1)\).
Split \(\|t/q+\alpha\|\) into dyads of size \(\rho\).
Write \(t_\alpha\in[-1/2,1/2)\) for the signed representative
of \(\theta+\alpha\). These frequencies are spaced at least
\(1/F_0^2\gg1/N\) apart on the circle. For a fixed band
we claim the squared sum of (10) over \(I\) costs
\[
                   \lesssim {N\over\rho}\sum_\alpha|z_\alpha|^2.
                                                                    \tag{11}
\]
To verify this, both the discrete and the continuous
integrated square of \(\sum_\alpha u_\alpha e(t_\alpha x)\)
over \(|x|\le C_1N\), with fixed \(C_1\), are
\(\preceq N\sum|u_\alpha|^2\). This follows by opening
the square: each row of the kernel has absolute sum
\(O(NL)\) by spacing and the reciprocal-distance bound
off the diagonal. If the interval length \(R\le1/\rho\),
use Cauchy on each interval, disjointness and this
discrete bound to prove (11).

If \(R>1/\rho\), a sum on any subinterval with no log
weight is a difference of endpoint values of
\[
           D(x)=\sum_\alpha {z_\alpha e(t_\alpha x)
                                       \over 1-e(t_\alpha)} .
\]
By partial summation it suffices, at cost \(O(L)\), to
bound the largest such subinterval sum in each \(K\cap I\).
Choose the endpoints realizing each maximum. For each
endpoint type separately, alternating the intervals in
order yields two lists with spacing at least \(R\):
there is an entire intervening interval. For either list
the fundamental theorem of calculus and Cauchy, averaged
on disjoint intervals of radius \(1/(4\rho)\) around
the chosen points, give
\[
    \sum_j |D(x_j)|^2\ll
       \int_{|x|\le C_1N}
             \big(\rho|D(x)|^2+\rho^{-1}|D'(x)|^2\big)\,dx .
\]
Here \(C_1\) can be fixed since \(1/\rho\ll qF_0\ll N\).
As \(|t_\alpha|\asymp\rho\), the continuous bound proves
(11) in this case too.

Sum (11) at logarithmic cost. At fixed \(d\) the complete
grid of \(d\) fractions has spacing \(1/d\), and the
nearest nonresonant point has distance at least \(1/(qd)\).
The sum of reciprocal nonzero distances is thus
\(O(qd+dL)\). Consequently the total is
\[
        \lesssim Nq\sum_{d\le F_0}{d\over [G,d]^2}
               \lesssim Nq/G\lesssim N^{4/3}/G.
\]
For the second inequality expand \((G,d)^2\) over
divisors of \(G\) as in Section 2. This finishes (9).

## 4. Coefficients of the deleted arcs

Use a primed wave with divisor \(H\) on the other side.
For the moment keep the two waves fixed independent of
\(n\), but use the actual physical intervals \(I_n=[1,n]\)
on both. In the integral over \(W_n\), with multiplier
\(e(-n\theta)\), write \(C_n\) for the integral of
\(M_{I_n} M'_{I_n}\) and \(D_n\) for the remainder.
We have
\[
        |D_n|\lesssim {N^{5/6}\over\sqrt{GH}},\qquad
           \sum_{N\le n\le2N}|D_n|^2
                         \lesssim {N^{7/3}\over GH}.              \tag{12}
\]
The first bound is Cauchy and (9) on
\(E_{I_n}S'_{I_n}+M_{I_n} E'_{I_n}\); it also holds
for waves chosen at that target.

For the second, decompose the physical prefixes by
a binary partition of \([1,2N]\), enlarging to a power
of two. At one length each target selects at most one
interval from a disjoint family. Decompose both prefixes
this way, using additivity also for (7). For the varying
arcs on \(W^+\) use two ranks: \(q\) and \(q|\beta|\),
the latter ranked against the possible \(\gamma_n\)
in increasing order. The two initial segment tests
have the same binary decompositions into a total of
\(O(L^2)\) levels with at most one mask selected from
a disjoint family per level. This uses the underlying
fixed fractions on \(W^+\), so incurs no multiplicity.
For fixed levels, intervals \(I,I'\) and mask \(W\),
Bessel on the selected targets costs for the first
product at most
\[
             \int_W |E_I|^2|S'_{I'}|^2 .
\]
On summing the masks and intervals, the second and
third lines of (9) bound the sum by
\(\lesssim (N^{4/3}/G)(N/H)\). Swap the roles for
the other product. Sum over levels at logarithmic cost.
This proves (12).

Next, suppose \(w\mid G,H\) and \(w\nmid n\). Then
\[
                |C_n|\lesssim N^{2/3}{(w,n)\over w}.             \tag{13}
\]
Indeed, write \(c_q(n)=\sum_{t\bmod q}^* e(-nt/q)\).
As the model is independent of the reduced numerator,
\[
 C_n=\sum_{q\le Q_n} c_q(n)
          \int_{|\beta|\le\gamma_n/q}
           M_{q,I_n}(\beta)M'_{q,I_n}(\beta)e(-n\beta)\,d\beta .
\]
With \(q\) extended over all positive integers and \(\beta\)
over the whole real line, this is zero. To see this and
justify convergence, first use (8) with \(w\) in place
of both divisors, valid by restriction, and
\(|c_q(n)|\le(q,n)\). On a dyad of scale \(T\),
\[
 \sum_{q\sim T}(q,w)^2(q,n)
     \ll T\sum_{u\mid w,\ v\mid n}{u^2v\over [u,v]}
                         \lesssim T w(w,n).                     \tag{14}
\]
Each summand on the right before summing divisors is
\(u(u,v)\le w(w,n)\). Hence the integral and sum converge
absolutely for sufficiently small \(\delta\), even with
absolute values on the individual labels of the models.
The cost of the extension is
\[
 \ll_\delta {N^{1+2\delta}\over w^2}
     \sum_{q\ge1}{(q,w)^2(q,n)\over q^{2-2\delta}}
                  \min(1,q/Y)
                    \lesssim N^{2/3}{(w,n)\over w},               \tag{15}
\]
where the last bound takes \(\delta\) arbitrarily small
in terms of the requested power loss. Use \(Q_n\ge Y/2\),
\(N\gamma_n\gg Y\) and (14) dyadically.

For fixed labels or progression moduli the extended
integral is independent of \(q\) after extracting
the arithmetic multipliers
\[
       {\mu(q/(a,q))\over\varphi(q/(a,q))}
           \quad\text{or}\quad {\bf1}_{q\mid f}.
\]
These and \(c_q(n)\) are multiplicative. Choose a prime
\(p\) with \(v_p(w)>v=v_p(n)\). Both multipliers are
one on \(p^j\) for \(0\le j\le v+1\).
Since \(c_{p^j}(n)\) vanishes for \(j>v+1\) and
\(\sum_{j=0}^{v+1} c_{p^j}(n)=0\), summation in this
local factor gives zero. This proves (13).

The same argument gives
\[
                |C_n|\lesssim N^{2/3}                           \tag{16}
\]
for two von Mangoldt waves on fixed unequal target gcds,
with no common divisor condition: take \(w=1\) in the
tail calculation. For the vanishing choose a prime and
orientation so \(B=v_p(b)<\min(v_p(a),v_p(n))\);
such a choice exists for each pair. The product of the
multipliers is one up through \(p^B\), is \(-1/(p-1)\)
at \(p^{B+1}\), and is zero above. The local sum equals
\(p^B-\varphi(p^{B+1})/(p-1)=0\).

## 5. Resolving the third gcd

Start with the classes \(r\nmid n\), where one has
the identity
\[
 {\bf1}_{(a,b)=r,\ (a,n)=d,\ (b,n)=e_0}
 =\sum_{\substack{r\mid w,\ w\le Q^+\\
                       d\mid g\mid n,\ e_0\mid h\mid n}}
   \mu(w/r)\mu(g/d)\mu(h/e_0)
     {\bf1}_{[w,g]\mid a}{\bf1}_{[w,h]\mid b}.                   \tag{17}
\]
All \(w\) here satisfy \(w\nmid n\). In every nonempty
case set \(G=[w,g]\le Q^+\), \(H=[w,h]\le Q^+\). The full
circle integral vanishes identically: every frequency
from the product is a multiple of \(w\), unlike \(n\).
Thus (1) costs just the negative of the deleted integral.

We specify how to carry (12)–(13) through the records
and the moving cutoffs. Fix \(r,d,e_0,w,g,h\), keep only
the appropriate targets, and sum over label dyads.
First use a common twist \(\exp(iu\cdot(x_i+y_j))\) in
place of each box. As in [P], Section 6, rank the two
lists in each moving comparison, with ties ordered for
the specified endpoint convention. The Fourier expansion
of an interval of rank differences modulo an integer
more than twice the rank range writes the test as
products of separate unit-bounded multipliers with
total coefficient mass \(O(L)\); this follows from
the geometric sum. Use this for activation intervals,
short-label bounds, and the moving cutoffs in the
long weights. In particular use [S], (26),
\[
 R_n(a,\cdot)=\Lambda-\Lambda_{\le d_{n,a}}
       -\mu_{\le d_{n,a}}*\log
       +\mu_{\le d_{n,a}}*\Lambda_{\le d_{n,a}}*{\bf1}
\]
on each Vaughan side. Use \(ai^2\le P_n,\ aj^2\le P_n\)
for the two truncated factors. Before separation impose
\(f\le F_0\) on free moduli \(ai\) or \(aij\), automatic
on the true support, and \(ak\le F_0\) in the truncated
single \(\Lambda\) term. Subtract the corrections for
\(k\le U_n\) on \(ak\le Q^+ U_{2N}\ll F_0\). Each wave
after separation is of (6), still with divisor \(G\)
on the left and \(H\) on the right, since every modulus
and every physical frequency retains its label as a
factor. Coefficients after collecting factorizations
obey the required divisor bounds. Split the remaining
\(\Lambda\) waves into long dyads. No physical prefix
or deleted-arc test has been separated in this step.
We have fixed waves times unit-bounded target multipliers,
with only logarithmic losses.

For disjoint families apply [P], (20), with **one**
dual normalization \(\sum_{n,B}|z_{n,B}|^2=1\) for the
squared estimate in (12). That formula bounds by
\(\preceq1\) the integral of the \(\ell^2_n\) norm of the
Fourier transforms of the dual box functions, extended
by nearest cells and smoothed without changing values
on the grid. Inversion, Cauchy in \(n\) and (12)
prove the same bound up to logs on summing squared
box moduli. For (13) or either pointwise bound in
(12), (16), use the single-target version with
\(\sum_B|z_{n,B}|^2=1\). This is valid separately for
the two parts: define them box by box by integrating
the common-twist expressions against the smoothed
indicator transform. They sum to the initial quantity
by linearity, and the models in (7) are linear on each
side. All transforms are absolutely integrable at
fixed \(N\). The estimates are uniform also for a family
attaining the supremum at each target, since only
finitely many grid assignments occur.

At each target the indices of (17) at a fixed \(w\)
give at most \(\tau(w)\tau(n)^4\) choices including
the classes. Thus (13) costs in total
\[
   \lesssim N^{2/3}\sum_{w\le Q^+}{(w,n)\over w}
                  \lesssim N^{2/3}
\]
by summing over divisors of \(n\). In (12) the pointwise
cost has total \(\lesssim N^{5/6}\sum_{w\le Q^+}1/w\),
proving the first line of (5).

For the mean square of the errors in (12), use Cauchy
over the indicated choices at each target for fixed \(w\),
then sum the squared bound over the possible indices.
The result for this \(w\) is
\[
   \lesssim N^{7/3}
       \sum_{g,h\le Q^+}{\tau(g)\tau(h)\tau(w)\over
                                   [w,g][w,h]}
                     \lesssim {N^{7/3}\over w^2},                \tag{18}
\]
because
\(\sum_{g\le Q^+}1/[w,g]=w^{-1}\sum_{g\le Q^+}(w,g)/g
\lesssim 1/w\).
Take square roots before adding the \(w\)'s by the
norm triangle inequality. Together with the squared
pointwise cost from (13) this proves
\[
                    {\cal M}(r\nmid n)\lesssim N^{7/3}.          \tag{19}
\]

For \(r\mid n\) the only possibility is \(r=(d,e_0)\),
since \((a,b,n)=(d,e_0)\). For fixed \(d,e_0\) use the
lists for this one triple, remove the test \((a,b)=r\),
and subtract the classes with common gcd not dividing
\(n\), using those same lists. The subtractions together
cost (19): this is one further choice of the lists for
each triple with \(r\nmid n\). Missing necessary label
divisibilities in such copies can be imposed by emptying
the corresponding lists. The operation cannot enlarge
the sum-coordinate grid.

For the unrestricted-common-gcd terms apply [P],
(2)–(3). Its proof also allows the lists on each side to
depend on both \(d,e_0\): in [P], Section 6, this pair
is fixed through the entire inversion (19) there.
Only independence of the further divisor indices is
needed for the common term at fixed lcm. The subsequent
norm sums use the triangle inequality or Cauchy over
the classes and require no consistency between them.
Explicitly the main terms after inversion survive only
for \(d=e_0\mid\ell\); for each \(\ell\) one still adds
at most \(\tau(\ell)\) separately estimated norms,
and the error has the same \(\tau(n)^4\) count.
Here off the diagonal means exactly \(d\ne e_0\) on
the retained \(r\mid n\) part, and \([r,d,e_0]=[d,e_0]\).
This proves (2)–(3) by the triangle inequality.
For (4) use (3) on dyads before adding:
one need only take \(4AB_1>N^{1/2}\exp(L^{3/50})\).
In particular no separation is required on the artificially
added pairs in the subtraction. This proves Theorem 1.

For the second line of (5) it also remains only to treat
unequal \(d,e_0\) without the test on the common gcd.
Fix \(n\); the two exact gcd conditions may be kept
directly in the label coefficients. For the deleted
arcs use (12) and (16) with \(G=H=1\), using the
actual \(k,l>U_n\) as interval restrictions in the
respective von Mangoldt dyads, then the single-target
box transfer. For the full circle choose the prime and
orientation as for (16), now depending only on the
two gcds: \(v_p(e_0)<v_p(d)\). The equation \(ak+bl=n\)
forces \(p\mid l\), leaving only \(O(L)\) possibilities
for \(l\) with nonzero weight since it must be a
positive power of \(p\). For each \(b,l\) the positive
remainder \(n-bl\) has only divisor-many factorizations.
This contribution is \(\lesssim Y\), even absolutely
before grouping in disjoint boxes. Sum over at most
\(\tau(n)^2\) target gcd pairs. This proves the second
line of (5).

## 6. Pointwise passage to the bilateral weights

For completeness we give a local-model proof of the
mixed estimate used here. Its exponent is not new; see
the earlier mixed input discussed in Notes 51–52.
It suffices by Section 5 to fix \(n,d,e_0\) and ignore
the common gcd, keeping these target gcd tests in the
label coefficients. The box transfer is at this single
target. By the expansion in Section 5 we need to bound
the integral in (1) with a progression or compact wave
on at least one side, with \(G=H=1\).
The compact wave costs \(\lesssim\sqrt{NF_0}\) by
Parseval and Cauchy. A von Mangoldt wave with \(P<A\)
costs similarly \(\lesssim N^{5/6}\) against any wave.

By (10), a progression wave has an exact expansion
\[
         \sum_{q\le F_0}\sum_{t\bmod q}^*
                              D_q(\theta-t/q),\qquad
      |D_q(\beta)|\lesssim {N\over q(1+N\|\beta\|)} .              \tag{20}
\]
The profile at each denominator is independent of the
numerator, by the condition \(q\mid f\) on its defining
sum. The bound follows by partial summation of geometric
sums including the log weight. We always use the physical
prefix; in this section suppress it in the notation.

First pair (20) with a von Mangoldt wave with \(P\ge A\).
Around each center on the entire interval \(|\beta|\le1/2\),
use its model (7). For this calculation there is a separate
decomposition for every center, with no disjointness
assumption. The error satisfies
\[
       \sum_{t\bmod q}^*\int_{|\beta|\le R}|E(t,q,\beta)|^2d\beta
                         \lesssim A+q(1+NR)
\]
by [S], (7), as in Section 2. On a dyad \(1+N|\beta|\asymp T\)
meeting the deep region one has \(qT\gg Y\), since the
own arc is deleted for \(q\le Q_n\). By Cauchy the
absolute contribution with this error for a fixed \(q,T\)
is
\[
          \lesssim {N\over qT}
                   (qT/N)^{1/2}(A+qT)^{1/2}\ll\sqrt N.
\]
Thus these terms cost \(\lesssim F_0\sqrt N\).

If both waves are of type (20), the products with
distinct centers cost \(\lesssim F_0^2\) even without
oscillation. Indeed centers \(t/q,z/s\) at positive
distance \(\Delta=\|t/q-z/s\|\) cost
\(\lesssim 1/(qs\Delta)\) by (20): one distance at a
time is at least \(\Delta/2\), and use the integral bound
on the other. For each \(q,s\) the positive differences
come in steps of \((q,s)/(qs)\) with multiplicity at
most \(2(q,s)\) per distance. The total per \(q,s\)
is therefore \(\lesssim1\).

It remains to pair \(D_q\) with the model (7) at its
center, or with another \(D'_q\) at the identical center.
Both profiles obey (20) on \(|\beta|\le1/2\) and are
independent of the reduced numerator, by (8) and (20).
For this product retain only the deletion of its own
arc if \(q\le Q_n\); otherwise use the whole circle.
Upon summing the target phases over the numerator, the
total cost is at most
\[
       \lesssim N\sum_{q\le F_0}{(q,n)\over q^2}
                               \min(1,q/Y)\lesssim N^{2/3}
\]
as in (15). Restoring the other deletions costs at most
\(\lesssim F_0\). Indeed a distinct arc \(z/s\), \(s\le Q_n\),
lies at distance at least \(\Delta/2\) from \(t/q\),
as \(F_0\gamma_n=o(1)\) and \(\Delta\ge1/(qs)\).
Its contribution is
\(\lesssim \gamma_n/(s q^2\Delta^2)\).
The same spacing and multiplicity give total
\(\lesssim\gamma_n s/(q,s)\) per denominator pair;
sum over \(s\le Q_n,\ q\le F_0\).

Since \(F_0\sqrt N\ll N^{255/256}\) and \(F_0^2\) is
smaller, the mixed estimate follows. Together with
the first two lines and the subtraction in Section 5,
this proves the last line of (5).

## 7. Sources and scope

* [P] Research note 65, *Divisor classes of the target
  in the two signed B22 integrals*, frozen proof SHA-256
  692ace5a107330c81b0bd01f29f0d8c0da30cfeca7f6e4de4fae1df073820897.
  That result resolves the two target gcds without
  subdividing by \((a,b)\).
* [S] Research note 64, revision 1, *A scale-weighted
  mean square for the signed B22 integrals*, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  especially Sections 2 and 6. The lattice input behind
  [P] and [S] is Zhou, Zou, Yang, Miao and Yang, Hexagon
  2612.01454v1, Lemma 3.2. We make no improvement to the
  ordinary binary Goldbach exponent there.
* [D] External primitive Dirichlet critical-line theorem,
  including conductor one, OpenAI family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1, as in [S],
  Section 7. We use this result via the local estimates
  and [P], not a new local rebuild. Verification of
  that input does not check this application.
* Note 38 already gives a \(5/6\) pointwise error with
  an arithmetic correction for specific von Mangoldt
  comparisons under [D]. We do not claim that exponent
  itself as new. Note 52 already uses the three-gcd test, its inversion
  and an off-diagonal pointwise deletion at exponent
  \(599/600\) for its gates without [D]. Section 6 above
  recovers the earlier mixed exponent \(255/256\) using
  [D], independently of that pointwise proof. For the
  background on mixed terms see Note 51, Section 8,
  and the upstream bilateral split, PR 9933. The use of
  (4) for Note 61 is by the direct record encoding in [P],
  not by an appeal to its deletion error.

All results concern the deep integral (1), not an
unrestricted prime-pair count or an exceptional-set
record for classical Goldbach. There is no all-target
bound of order \(o(n)\) here on the remaining diagonal.

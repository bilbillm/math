# A square-root comparison between the two B22 long weights

**Research note 70.** 15 December 2026 UTC. AI-assisted paper draft.

We give the signed difference between the bilateral
Vaughan integral and the von Mangoldt integral by an
explicit sum involving no long prime pairs. The squared
sum of the comparison error is at most \(N^{2+o(1)}\)
across all three-gcd classes, including the unit class.
This also transfers both arithmetic comparisons of
Note 69 to the bilateral integral. We do not bound
the remaining signed convolution by this error. We
use the external Dirichlet critical-line theorem [D].

## 1. Statement

Use the notation of [A] (Note 69). Thus \(N\le n\le2N\)
are integers, \(L=1+\log N,\ Y=N^{1/3}\),
\(U_n=\lfloor n^{1/16}\rfloor,\ Q_n=\lfloor n^{1/3}\rfloor\),
\(\gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n\).
On the circle of mass one let \(W_n\) consist of the
arcs of radii \(\gamma_n/q\) at reduced fractions
\(t/q\), \(q\le Q_n\). Use \(e(x)=\exp(2\pi i x)\),
\(n^{1/4}<a,b\le Q_n\). Put
\[
   F_n=U_n\lfloor n^{111/256}\rfloor,\quad
   F=F_{2N}\ll N^{127/256},\qquad
   d_a=\lfloor\sqrt{F_n/a}\rfloor .
\]
We keep \(n\) implicit in \(d_a\). For the von Mangoldt
and Vaughan choices use respectively
\[
 L_a(k)=\Lambda(k),\qquad
 V_a(k)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(k)
\]
with Dirichlet convolution and strict truncations.
Write \(i=0,1\) for these choices \(R_a^0=L_a,\ R_a^1=V_a\)
respectively; on the right use \(j=0,1\) similarly.
Define
\[
 T^{ij}_n(a,b)=\int_{\mathbb T\setminus W_n}e(-n\theta)
    \sum_{U_n<k\le n/a}R^i_a(k)e(ak\theta)
    \sum_{U_n<l\le n/b}R^j_b(l)e(bl\theta)\,d\theta .              \tag{1}
\]
Thus \(T^{00}=T\) of [A]. The offset zero is included.

Here is the finite correction. For each \(q\le F\)
and \(1\le m\le n\) set
\[
 \begin{split}
 K_{a,q}&={1\over a}{\mu(q/(q,a))\over\varphi(q/(q,a))},\\
 F_{a,q}(m)&=-\sum_{\substack{r\le d_a\\q\mid ar}}
                         {\mu(r)\over ar}\log{m\over ar}
    +\sum_{\substack{r,s\le d_a\\q\mid ars}}
                         {\mu(r)\Lambda(s)\over ars},\\
 D^i_{a,q}(\beta)&=\sum_{m=1}^n
                   \big(K_{a,q}+i F_{a,q}(m)\big)e(m\beta).
 \end{split}                                                       \tag{2}
\]
In the last formula \(i\) is the index zero or one.
Write \(c_q(n)=\sum_{t\bmod q}^*e(-nt/q)\), a star
denoting reduced numerators. Put
\[
 \begin{split}
 {\cal R}_{q,n}&=
  \begin{cases}
  \{\beta\in[-1/2,1/2]:|\beta|>\gamma_n/q\},&q\le Q_n,\\
  [-1/2,1/2],&q>Q_n,
  \end{cases}\\
 \Delta^{ij}_n(a,b)&=\sum_{q\le F} c_q(n)
       \int_{{\cal R}_{q,n}} e(-n\beta)
         \big(D^i_{a,q}D^j_{b,q}-D^0_{a,q}D^0_{b,q}\big)
                                                  \,d\beta .
 \end{split}                                                       \tag{3}
\]
Products are at \(\beta\). Each center omits only
**its own** arc in (3). This is part of the assertion,
not the original mask. Formula (2) uses \(\Lambda\)
only at small arguments \(s\le d_a\) and similarly on
the right.

Use \(Z_n,{\cal V}\) exactly as in [A], (4). For clarity,
the classes are \(\mathfrak c=((a,b),(a,n),(b,n))\),
where parentheses denote gcd and square brackets lcm.
For a kernel \(J\), \(Z_n(J)\) sums over **all** classes
the quantities
\[
       \sup_{\mathcal B}
       \left(\sum_{B_0\in\mathcal B}
        \left|\sum_{a,b\ \mathrm{in\ class}} J_n(a,b)
             \sum_{\substack{i',j'\ {\rm active}\\
                              x_{i'}+y_{j'}\in B_0}}
                           u_{i'}v_{j'}\right|^2\right)^{1/2},
       \qquad {\cal V}(J)=\sum_{n=N}^{2N}Z_n(J)^2 .
\]
The finite disjoint boxes are chosen independently at
each target and class with arbitrary endpoint conventions.
Each side has fixed lists per label allowed to depend
on \(N\) and the whole class. A record has a coefficient,
a vector of fixed dimension and a target interval; both
intervals must contain \(n\). The absolute coefficient
mass per list is at most \(L^c\tau(a)^c\) or \(L^c\tau(b)^c\)
and sizes are polynomial in \(N\). Distinct possible sums
on the full lists in each coordinate lie in \([-cL,cL]\)
with spacing at least \(N^{-c}\). Complexity constants
are fixed. Write \(\lesssim\) for an upper bound allowing
a factor \(O_\epsilon(N^\epsilon)\) for every \(\epsilon>0\).

**Theorem 1.** With [D], put
\(E^{ij}=T^{ij}-T^{00}-\Delta^{ij}\). Then
\[
 \begin{split}
 {\cal V}(E^{ij})&\lesssim N^2,\qquad
                Z_n(E^{ij})\lesssim N^{255/256},\\
 Z_n(\Delta^{ij})&\lesssim N^{2/3},\qquad
              {\cal V}(T^{ij}-T^{00})\lesssim N^{7/3}.
 \end{split}                                                       \tag{4}
\]
The pointwise bounds allow lists chosen anew. These
estimates also apply to the structured moving tests
in [A], Section 1. In particular for the bilateral
choice \(i=j=1\) the uncorrected squared comparison
in (4) includes the diagonal \((r,r,r)\). The pointwise
exponent itself is not new for the earlier mixed
estimate.

**Corollary 2.** With the arithmetic functions in
[A], (2), (3), (6), one has
\[
 \begin{split}
  {\cal V}(T^{ij}-C-D^\partial-\Delta^{ij})&\lesssim N^2,\\
  {\cal V}(P-T^{ij}-B-M+\Delta^{ij})&\lesssim N^2
                         \quad\text{for the structured lists}.
 \end{split}                                                       \tag{5}
\]
The first line, but not the second, permits the general
records including the actual clipping tests encoded in
Note 65, Section 7. On restricting the class sum to
triples not all equal, also
\[
                  {\cal V}(T^{ij}+B-\Delta^{ij})\lesssim N^2      \tag{6}
\]
for the general records. Indeed use (4), [A], (5), (8)
and [C] (Note 68), (2), respectively. Here \(C\) is
the two-sided centered true-prime convolution, \(P\)
counts true prime pairs with their logarithmic weights,
and \(B\) is the original-radius continuous model from
[C]. In particular the sign of \(\Delta^{ij}\) changes
when solving for \(P-T^{ij}\).

## 2. Exact grids and the reductions

Apply [A], Section 2. Fix the class and the three
Möbius inversion indices \(w,g,h\), giving
\(G=[w,g]\mid a,\ H=[w,h]\mid b\), with
\(G,H\le Q^+=Q_{2N}\). On fixed label dyads
\(a\sim A,\ b\sim A'\), half-open of ratio two,
the fixed coefficients have moduli \(\lesssim1\).
As there, a squared estimate \(\lesssim N^2/(GH)\)
suffices after common twists in the record vectors.
For a pointwise bound of exponent \(\lambda\) it suffices
to have \(\lesssim N^\lambda/\sqrt{GH}\).
Indeed for fixed \(w,n\) at most \(\tau(w)\tau(n)^4\)
choices occur. Cauchy and
\(\sum_{g\le Q^+}\tau(g)/[w,g]\lesssim1/w\)
give squared cost \(\lesssim N^2/w^2\) before taking
square roots and adding \(w\). For boxes use the single
global dual normalization of [A], Section 2, and its
integrated Fourier bound. The structured choices there
also separate into common twists of total subpower mass.
The comparison of polynomial-size lists by ranks costs
\(O(L)\) by a cyclic interval Fourier series; all
separations below allow bounded target factors.

Expand the identity
\[
 V_a=\Lambda-\Lambda_{\le d_a}
           -\mu_{\le d_a}*\log+
                   \mu_{\le d_a}*\Lambda_{\le d_a}*{\bf1}.
\]
The two free terms use \(ar^2\le F_n\) and, in the
second, \(as^2\le F_n\). Separate these by ranks,
first imposing the fixed support \(f=ar\le F\) or
\(f=ars\le F\), respectively. Expand
\(\log(m/f)=\log m-\log f\). The resulting free
waves on a prefix \(1\le m\le n\) have the form
\[
  S^G_n(\theta)=\sum_{\substack{f\le F\\G\mid f}}\xi_f
             \sum_{\substack{1\le m\le n\\ f\mid m}}
                        (\log m)^l e(m\theta),\qquad l=0,1 .     \tag{7}
\]
Use the constant one at \(l=0\); \(|\xi_f|\lesssim1\)
by divisor counting. The superscript indicates the
divisibility, not the type of logarithm. The remaining
long wave, here written on the right, is
\[
   S^\Lambda_n(\theta)=
       \sum_{\substack{b\sim A',\ H\mid b\\ bk\le n}}
                      v_b\Lambda(k)e(bk\theta),\qquad k\ge1
                    \ \text{in the sum}.                        \tag{8}
\]
All compact corrections from \(k\le U_n\) or \(k\le d_a\)
and the corresponding right cuts have coefficients
\(\lesssim1\), supported on multiples of the respective
divisor up to \(O(F)\). Use ranks after imposing this
fixed support; \(Q^+U_{2N}\ll F\). These corrections
carry no model. With positive frequencies bounded by
\(2N\), Parseval for any one wave gives squared integral
\(\lesssim N/G\) on the left or \(N/H\) on the right.

Here and below \(W^+\) uses \(Q^+\) and
\(\Gamma=\max\gamma_n\) instead of the varying cuts.
Its arcs are disjoint for large \(N\) and its measure
is \(\lesssim1/Y\). On \(W_n\) use the joint prefix
tests \(q\le Q_n,\ q|\beta|\le\gamma_n\), decomposed
into binary levels as in [A], Section 5. Use the
fixed exterior of \(W^+\) and the corresponding
suffix tests for its complement as in [A], Section 3.
At fixed levels the selections are from disjoint
families. Physical prefixes likewise select from
disjoint integer intervals at each level.

A term containing a compact left wave has squared cost
\(\lesssim(F/G)^2 N/H\lesssim N^2/(GH)\).
Indeed use Bessel over targets with any one selection
of mask and physical intervals and then sum these
bounds. For the vector of compact interval sums use
the absolute mass \(O_\epsilon(N^\epsilon F/G)\);
for the other wave use Parseval over disjoint intervals.
Pointwise Cauchy costs \(\lesssim\sqrt{FN/(GH)}\).
Interchange the sides if needed. Thus each product
to study for the difference in (4) has one wave (7)
and one wave (7) or (8).

Write
\[
  D_n^{[l]}(x)=\sum_{m=1}^n(\log m)^l e(mx),\quad
  z_s=\sum_{\substack{f\le F\\G\mid f,\ s\mid f}}{\xi_f\over f},
                    \qquad |z_s|\lesssim1/[s,G].
\]
The exact grid expansion, as in [T] (Note 66), (10),
is
\[
 S^G_n(\theta)=\sum_{s\le F}\sum_{v\bmod s}^*
                          z_s D_n^{[l]}(\theta-v/s).              \tag{9}
\]
It follows from the complete grid for each \(f\).
On \(W^+\), with \(\theta=t/q+\beta\) at its unique
reduced center, let \(M^G_n=z_q D_n^{[l]}(\beta)\),
\(R^G_n=S^G_n-M^G_n\). In particular \(R^G_n\)
is exactly the sum in (9) over centers different from
\(t/q\). At an arbitrary indexed center \(t/q\),
\(q\le F\), the model of (8) is
\[
          M^\Lambda_n=K_q D_n^{[0]}(\beta),\qquad
  K_q=\sum_{b\sim A',\ H\mid b}v_b K_{b,q},
                       \qquad |K_q|\lesssim1/[q,H].              \tag{10}
\]
Both (9) and (10) have the appropriate versions on
physical subintervals. After assembly the fixed free
coefficients in (9) give exactly the \(F_{a,q}(m)\)
of (2), with the displayed signs.

## 3. Noncentral terms over the deleted arcs

We prove that each of
\[
          R^G_n S^\Lambda_n,\qquad R^G_n M^H_n,\qquad
                                  R^G_n R^H_n                    \tag{11}
\]
integrated on \(W_n\) with phase \(e(-n\theta)\)
has squared sum \(\lesssim N^2/(GH)\). The superscript
\(H\) denotes the second free wave, with its own
coefficients and logarithm choice. In particular in
a free-free product the integral over \(W_n\) can
use only the two central models. With (8) only the
**free** wave has been replaced in the first product
of (11).

Write \(\xi=t/q\) for the center in \(W^+\) and
\(\eta=v/s\) for a center of (9). For \(\eta\ne\xi\),
\[
 \|\theta-\eta\|\asymp\|\xi-\eta\|\ge 1/(qs),                    \tag{12}
\]
since \(F\Gamma=o(1)\). Here \(\|x\|\) is circular
distance to zero. We use the grid estimates
\[
 \begin{split}
 \sum_{\eta\ne\xi}{|z_s|\over\|\theta-\eta\|}
       &\lesssim F/G+q\lesssim\sqrt{N/G},\\
 {\cal P}_G(\xi):=\sum_{\eta\ne\xi}{|z_s|^2\over\|\xi-\eta\|}
       &\lesssim q/G,\qquad
             \sum_{t\bmod q}^*{\cal P}_G(t/q)\lesssim q/G .
 \end{split}                                                       \tag{13}
\]
All \(\eta\) sums here run through denominator \(F\).
For the first bound, the full \(s\)-grid costs
\(O(s(L+1/\|st/q\|))\) before its weight, omitting
the reciprocal at zero. Bound \(s|z_s|\) by a
subpower times \(\sum_{u\mid(s,G)}u/G\).
For \(s=uj\) use the period \(q/(q,u)\) in \(j\),
giving total
\(\lesssim\sum_{u\mid G}(u/G)(F/u+q/(q,u))\).
For the second line it suffices to sum over \(t\):
the complete \(q,s\) grids excluding equality cost
\(O(qsL)\) in reciprocal distance by the spacing
\(1/[q,s]\) and multiplicity \((q,s)\).
Use \(\sum_{s\le F}s/[s,G]^2\lesssim1/G\).

The first line of (13) bounds \(R^G_n\) in modulus,
up to logarithms, by the geometric sum and partial
summation. The squared integrals of \(M^H_n\) and
\(R^H_n\) on \(W^+\) are \(\lesssim N/H\), by
Parseval using \(\sum q/[q,H]^2\lesssim1/H\)
for the former. Thus each term of (11) costs
\(\lesssim N^{5/6}/\sqrt{GH}\) pointwise by Cauchy
and the measure of \(W^+\).

For the squared bounds, put \(k(x)=e(x)/(e(x)-1)\)
away from the integers. In each noncentral term use
\[
 \begin{split}
 D_n^{[0]}(x)&=k(x)(e(nx)-1),\\
 D_n^{[1]}(x)&=(\log n)D_n^{[0]}(x)
         -\sum_{m<n}\log(1+1/m)D_m^{[0]}(x).
 \end{split}                                                       \tag{14}
\]
The last sum can be treated termwise, restricting
targets by \(n>m\), with total cost \(O(L)\) in the
norm. Apart from bounded or logarithmic target factors,
there are two types:
\[
    L_G(\theta),\qquad
    U_{G,n}(\theta)=\sum_{\eta\ne\xi}
         z_s k(\theta-\eta)e(n(\theta-\eta)).
\]
Here \(L_G\) is independent of \(n\) for each fixed
summand, with \(|L_G|\lesssim\sqrt{N/G}\) by (13);
the central fraction \(\xi\) is fixed by \(W^+\).
A product of \(L_G\) with (8), with the other central
free model, or with \(L_H\), satisfies the required
squared bound by Bessel on the selections of Section 2.
For the other central model its vector over disjoint
physical intervals has integrated square \(\lesssim
N/H\) by the same Parseval argument.

For \(U_{G,n}\) times any of these three factors
the target phase becomes \(e(-n\eta)\).
The elementary dual large sieve at spacing at least
\(F^{-2}\) costs \(\lesssim N\) in the squared norm
on the target interval by absolute row sums. It
bounds the sum on every subset of targets as well.
Fix binary levels and sum the squared bounds over
their mask and physical choices. For each \(\eta\)
use Cauchy with weight \(|k(\theta-\eta)|\); the
integral of the weight outside the excluded central
arc in \(W^+\) is \(O(L)\) by (12). Disjointness of
the masks at their level now bounds the total by
\[
       \lesssim N\int_{W^+}{\cal P}_G(\xi)
                              \sum_I |S'_I(\theta)|^2\,d\theta , \tag{15}
\]
where \(S'_I\) is the other factor on a physical
interval, or just the one fixed \(L_H\). For \(L_H\)
use \({\cal P}_G\lesssim Y/G\) and \(|W^+|\lesssim
1/Y\). For the central model of (7) or (8) on the
right, the integrated square sum over intervals on
one arc is \(\lesssim N/[q,H]^2\) by Parseval.
By the **summed** estimate in (13) this suffices in
(15). For the residual of (8) after (10), the
integrated square sum over intervals and numerators
at denominator \(q\) is \(\lesssim Y/H\), by [A],
(17), with the original \(\Lambda\) as in [C],
and \(T_0=1+N\Gamma/q\). Thus the integrated square
on \(W^+\) is \(\lesssim Y^2/H\). Now the pointwise
\({\cal P}_G\lesssim Y/G\) suffices since \(Y^3=N\).

It remains to handle two upper endpoints. Call the
two noncentral fractions \(\eta=v/s,\ \zeta=u/r\),
with coefficients \(z_s,z'_r\). In the integral of
\(U_{G,n}U_{H,n}\) against the target phase, change
variables for each pair to
\(x=\theta-\eta-\zeta\) on the circle. The remaining
phase is \(e(nx)\). Apply Bessel on the targets for
each fixed binary mask selection. At a fixed level,
although the shifted masks need not be disjoint in
\(x\), for **each pair** they are disjoint. The sum of
squared moduli of the shifted coefficient functions
is therefore at most the square of the total absolute
sum over pairs. By (12) that absolute sum is bounded
up to a constant by
\[
 \sum_{\eta,\zeta}
 { |z_s z'_r|\over\|x+\eta\|\ \|x+\zeta\|}
    {\bf1}_{\|x+\eta\|\ge c_1/(rY)}
    {\bf1}_{\|x+\zeta\|\ge c_1/(sY)}                            \tag{16}
\]
for some fixed \(c_1>0\). The **opposite** denominators
in the two restrictions are essential. Interpret
the summands as zero when either test fails.

We bound the \(L^2\) norm of (16) by
\(\lesssim N/\sqrt{GH}\). Split \(s\sim S,\ r\sim R\);
inside the first grid also fix \(u_1=(s,G)\), inside
the second \(u_2=(r,H)\). These choices cost a
subpower. With the restrictions relaxed to
\(c_1/(2RY), c_1/(2SY)\), the sum factors. In the
first factor, at most one nearest fraction to \(-x\)
is set aside, breaking ties in any fixed way.
The others contribute \(\lesssim S/G\) by spacing
\(\gg u_1/S^2\) and the coefficient bound
\(\lesssim u_1/(SG)\). The nearest term, if admitted,
has pointwise size \(\lesssim RY/S\), and squared
integral
\[
             \lesssim RY\sum_{s\sim S}s/[s,G]^2
                         \lesssim RY/G .
\]
Indeed integrate the squared reciprocal distance outside
the relaxed cutoff for each fraction and sum. The same
statements hold with \(R,H\) and \(S,G\) exchanged.
The product of the two nearest terms is bounded by
\(\lesssim Y^2\lesssim N/\sqrt{GH}\), since
\(G,H\ll Y\). The other products satisfy the required
norm estimate by the far pointwise bounds and the
single nearest integral estimates, using
\(S,R\le F\ll\sqrt N,\ RY,SY\ll N\).
This completes (11).

## 4. Two free waves on the whole circle

With both waves free, expand (9) twice on the whole
circle. Equal centers give the corresponding part of
(3) with full displacement interval. The integral over
\(W_n\) subtracts the central product there up to
(11). This gives exactly the required region
\({\cal R}_{q,n}\) for the equal-center term.

We detail the cost of unequal centers. For
\(\eta\ne\zeta\) orthogonality leaves the sum over
\(m+m'=n,\ m,m'\ge1\) with phase
\(e(-m\eta-m'\zeta)\). The two log weights can be
written as sums of lower cuts \(m\ge u,\ m'\ge v\)
of logarithmic total mass by telescoping; for a
constant use the cut at one. Fixing these cuts,
restrict to \(n\ge u+v\). The geometric progression
over \(u\le m\le n-v\) gives an \(e(-n\eta)\)
and an \(e(-n\zeta)\) term with coefficients
independent of \(n\) and bounded by
\(O(1/\|\eta-\zeta\|)\) before the grid weights.

As in [A], (26), for each \(\eta\) the sum of
\(|z'_r|/\|\eta-\zeta\|\) over unequal \(\zeta\)
is \(\lesssim F\). Indeed use the full grid, then
sum \(L+1/\|r\eta\|\) by periods through \(F\),
omitting the reciprocal at zero. The sum of the
same bound's left side over \(\eta\) at denominator
\(s\) is \(\lesssim sF/H\), by the two-grid count
in (13) and \(\sum_{r\le F}r/[r,H]\lesssim F/H\).
Multiplying these estimates, then using the large
sieve on the \(\eta\) phase, gives squared cost
\[
         \lesssim {NF^2\over H}\sum_{s\le F}{s\over[s,G]^2}
                       \lesssim N^2/(GH) .
\]
Interchange the sides for the other phase. For just
one target the absolute cost is
\(\lesssim F^2/(GH)\), by the same two-grid count
without squaring. Together with Section 3 this proves
the needed comparison for two free waves.

## 5. A free and a von Mangoldt wave

Expand (9) on the full circle, and use the first
product in (11) on the deleted arcs. Up to those
errors this leaves, with \(\eta=v/s\),
\[
 \sum_{s\le F} z_s\sum_v^* e(-n\eta)
     \int_{{\cal R}_{s,n}} e(-n\beta)D_n^{[l]}(\beta)
                         S^\Lambda_n(\eta+\beta)\,d\beta .       \tag{17}
\]
In particular for \(s>Q_n\) the integral is over
the full displacement interval. Insert the model
(10) at every indexed center. Its contribution is
exactly the corresponding free-times-constant part
of (3). Denote the residual on the right for physical
interval \(I\) by \(E_I(v,s,\beta)\), and for the
prefix by \(E_n\).

The estimates of [A], (17)–(18), still hold with
\(s\le F\) in place of \(s\le Q^+\), with \(H\)
on the right and \(\Lambda\) in place of the
prime-only weight. To check the range, in [A], (19)
for \(H R_0\le1\), with \(R_0\) the displacement
radius, the rescaled denominator
\(s/(s,H)\le F\) is less than \(N/H\), hence in the
ambient range chosen there since \(H\ll N^{1/3}\).
The local bound [S], (7) permits this entire range,
and [C], (8) keeps the nonunit term when the long
scale is small. The twist heights and the vector
proof in [C], (9) are unchanged. The period and
orthogonality argument of [A] for \(H R_0>1\)
has no denominator restriction. The original
character estimate [S], (8) is for \(\Lambda\)
itself.

Consequently split \(s\sim S\), and use each signed
displacement band \(T_0\le N|\beta|\le2T_0\),
\(T_0\ge1\) dyadic, also the low band \(N|\beta|\le1\)
with \(T_0=1\). Restrict to denominators for which
the band can meet \({\cal R}_{s,n}\) for at least
one target. Then \(sT_0\gg Y\); in particular this
also holds on the low band. At each \(s\) we have
\[
 \begin{split}
 \sum_v^*\sum_I\int_{\rm band}|E_I|^2d\beta
                     &\lesssim sT_0/H,\\
 \sum_v^*\sum_I|E_I|^2&\lesssim NsT_0/H\qquad(\beta\ {\rm in\ band}),\\
 \sum_v^*\sum_I\left|\int_{D}E_I k(\beta)\,d\beta\right|^2
                     &\lesssim Ns/H .
 \end{split}                                                       \tag{18}
\]
The last assertion uses an interval \(D\) in a signed
non-low band and \(k(\beta)=e(\beta)/(e(\beta)-1)\).
Use arbitrary disjoint families of physical intervals.

For a single target use \(|D_n^{[l]}|\lesssim N/T_0\)
and Cauchy with the first line. This gives
\[
 \lesssim \sum_{s\le F}{N\over T_0[s,G]}
          \sqrt{sT_0/N}\sqrt{sT_0/H}
       \lesssim F\sqrt{N/H}/G
       \lesssim N^{255/256}/\sqrt{GH}.                          \tag{19}
\]
For the squared estimate we recall the moving tail
argument since here the denominators can be considerably
larger. On the low band expand \(e(m\beta)\) in
\(D_n^{[l]}\) into its exponential series. This
separates \(n\) and \(N\beta\) with total absolute
cost \(O(NL)\), using \(m\le2N\). The low band occurs
only at \(s>Q_n\) for large \(N\). On the non-low
bands use (14). The negative endpoint of the first
line and the individual fixed \(D_m^{[0]}\) in the
second line are independent of \(n\) and have size
\(\lesssim N/T_0\). Use Bessel in the original
frequency variable for these terms and the separated
low band. Split the moving tests and the physical prefix
of \(E_n\) into binary levels. Use the denominator suffix
for \(s>Q_n\); for \(s\le Q_n\) add the radial suffix
as in [A], Section 5. At each level the masks are
disjoint in indexed triples \((s,v,\beta)\); projection
to the circle has overlap \(O(1+S^2T_0/N)\) by
spacing. As in [A], (23), the first line of (18)
therefore gives squared cost
\[
       \lesssim (1+S^2T_0/N){N^2\over H}
                  \sum_{s\sim S}{s\over [s,G]^2 T_0}
                                 \lesssim N^2/(GH)              \tag{20}
\]
since \(S^2\ll N\).

Only the upper endpoint \(e(n\beta)k(\beta)\)
remains. The target phase is now \(e(-nv/s)\).
At \(s>Q_n\) use the dual large sieve at spacing
\(\gg S^{-2}\), of squared cost \(\lesssim N\)
on the full target interval. Together with the last
line of (18), the binary denominator suffix and
the disjoint physical choices, this costs
\(\lesssim (N^2/H)\sum s/[s,G]^2\lesssim N^2/(GH)\).
This also handles \(s\le Q_n\) if \(ST_0>C YL^2\)
for a sufficiently large constant, since the radial
suffix then selects the whole band.

For \(s\le Q_n,\ ST_0\ll YL^2\), divide the targets
into \(O(T_0)\) blocks of lengths at most
\(Z=\lceil N/T_0\rceil\), cutting also at changes
of the base-two floor. Here \(S^2\ll Z\), so the
squared large-sieve cost per block is \(\lesssim Z\).
Freeze the radial endpoint at a representative
\(\gamma_*/s\) on each block. The displacement interval
then depends only on \(s\) and the block, and the
same estimate follows by \(T_0Z\ll N\).
For the change in the radial endpoint,
\[
          N|\gamma_n-\gamma_*|/s
              \ll L^2(Y/(sT_0)+1/s)\ll L^2,
\]
using \(sT_0\gg Y\). At fixed
\(u=N(|\beta|-\gamma_*/s)\) the change is
\({\bf1}_{us>N(\gamma_n-\gamma_*)}-{\bf1}_{u>0}\),
another denominator order test. At fixed binary levels
the intersections with the denominator prefix stay
disjoint. With \(|k(\beta)d\beta|\ll du/T_0\) in
absolute differentials, use the large sieve at fixed
\(u\), the second line of (18), and Minkowski on
\(|u|\ll L^2\). The resulting squared bound is
\[
           \lesssim {N^2\over H}\sum_{s\sim S}
                     {s\over[s,G]^2 T_0}\lesssim N^2/(GH).
\]
This proves the required bounds for (17).

## 6. Assembly and size of the correction

By Sections 2–5 each product with at least one
free wave contributes its equal-center model on
the region of (3) up to the required errors. On
subtracting \(T^{00}\) there is no product of two
unchanged von Mangoldt waves left. Summing the
three possible model products with their signs
gives precisely \(\Delta^{ij}\). All bounds used
the common separated terms on both the integral
and the correction, so the transfers of Section 2
prove the first line of (4).

For completeness, even after taking absolute values
over label pairs the correction has the asserted
pointwise power. In (2), for each \(q\le F\) sum over
labels the moduli of the coefficients of \(1,\log m\)
in \(K_{a,q}+i F_{a,q}(m)\). The result is
\(\lesssim1/q\) by [A], (22) with the same divisor
bound for \(q>Q^+\), and
\(\sum_{q\mid f,\ f\le F}\tau(f)^c/f\lesssim1/q\)
for fixed \(c\). The geometric sum and Abel summation
bound \(D_n^{[l]}(\beta)\) by
\(\lesssim N/(1+N|\beta|)\) on the displacement
interval. Thus the absolute cost, allowing subpower
record masses, is
\[
           \lesssim N\sum_{q\le F}{(q,n)\over q^2}
                         \min(1,q/Y)\lesssim N^{2/3}.
\]
For the last step sum over divisors of \(n\) on either
side of \(Y\). This proves (4).

## 7. Inputs and distinctions

* [A] Note 69, *Two arithmetic comparisons for the signed
  B22 integral*, SHA-256
  e2766872185b2ed8976bf4e1d6ea3a290f3972fb63bf792a9d33a29b0a934ad1.
  [C] Note 68, *A square-root error on average after
  endpoint correction*, SHA-256
  ef54fff240e9ab694e9b21099676a1449a92559211998d2a6e72647deba5e502.
  The local and moving-endpoint estimates above use these
  papers. [D] is the external primitive Dirichlet
  critical-line theorem including conductor one, OpenAI
  family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1; it is an input,
  not a new rebuild here.
* [S] Note 64r1, *A scale-weighted mean square for the
  signed B22 integrals*, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f.
  [T] Note 66, *Three simultaneous gcd tests in the signed
  B22 integrals*, SHA-256
  2e624ec8f7d442bfc77013b2063e5cd583de6969ba33e1a657294934907118f5.
  [T], Section 6 already has the exact free grid and
  the mixed pointwise exponent for its scope, following
  the earlier mixed term work (see also the upstream
  bilateral split, PR 9933). [T] also gives the
  uncorrected squared upper exponent \(7/3\) on triples
  not all equal for either weight. The comparison
  after the explicit subtraction here is in the
  all-class norm. Its square-root scale refers to a
  root mean square, not to each target.

The arithmetic comparisons do not prove a new exceptional
count for ordinary Goldbach or a pointwise bound on the
remaining bilateral sum.

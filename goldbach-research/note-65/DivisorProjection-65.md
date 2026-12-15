# Divisor classes of the target in the two signed B22 integrals

**Research note 65.** 15 December 2026 UTC. AI-assisted paper draft.

We separate the labels by their two gcds with the target. One can
take absolute values between classes, and quadratic variation
over disjoint windows inside each class. The classes with unequal
gcds cost at most \(N^{7/3+o(1)}\) in squared norm, a power saving
over the unrestricted \(19/8\) scale. On the diagonal we retain
the stretched saving of Note 64r1 for separated labels. In particular
its estimate now applies after the moving prime marking and
actual amplitude tests of Note 61. We use the same external
primitive Dirichlet critical-line theorem [D] as Note 64r1.
This is not a pointwise proof.

## 1. Statement

Use the conventions and inputs of Note 64r1, abbreviated [S].
Put \(L=1+\log N\), write \(\preceq\) for an upper bound
allowing a factor \(O(L^C)\), and \(\lesssim\) for one allowing
\(O_\epsilon(N^\epsilon)\) for every \(\epsilon>0\).
All record complexity bounds are fixed. The letters
\((d,e)\) and \([d,e]\) in arithmetic expressions denote gcd
and lcm. The target interval consists of **all integers**
\(N\le n\le 2N\). For clarity the kernel is
\[
 \begin{split}
 T_n(a,b)&=\sum_{\substack{k,l>U_n\\ ak,bl\le n}}
 R_n(a,k)R'_n(b,l)
  \int_{\mathbb T}J_n(\theta)e((ak+bl-n)\theta)\,d\theta,\\
 U_n&=\lfloor n^{1/16}\rfloor,\quad Q_n=\lfloor n^{1/3}\rfloor,
 \qquad P_n=U_n\lfloor n^{111/256}\rfloor,\qquad
 d_{n,a}=\lfloor\sqrt{P_n/a}\rfloor .
 \end{split}                                                     \tag{1}
\]
The labels satisfy \(n^{1/4}<a,b\le Q_n\). Either side uses
\(\Lambda\) or \(\mu_{>d_{n,a}}*\Lambda_{>d_{n,a}}*{\bf1}\),
independently, where \(*\) here is Dirichlet convolution.
Write \(e(x)=\exp(2\pi i x)\); use probability measure on
the circle and distance \(\|x\|\) to the nearest integer.
The indicator \(J_n\) deletes the arcs of radii
\(\gamma_n/q\) at reduced numerators over \(1\le q\le Q_n\),
where \(\gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n\).
The zero offset in (1) is included.

For **each** \(d\mid a\) allow a list of records as in [S],
Section 1: a target interval, complex coefficient \(u_i\),
and vector \(x_i\) of fixed dimension; on label \(b\) use
its own lists for \(e\mid b\), with \(v_j,y_j\). There are
polynomially many records. The absolute coefficients of each
list sum to at most \(L^C\tau(a)^C\) or \(L^C\tau(b)^C\)
on the respective sides. Distinct possible coordinate sums
in each coordinate of \(x_i+y_j\) lie in \([-CL,CL]\) and
are spaced by at least \(N^{-C}\). The lists may depend on
\(N\). Take
\[
 Y_{n;d,e}(B)=\sum_{\substack{a,b\ {\rm in\ range}\\
                          (a,n)=d,\ (b,n)=e}} T_n(a,b)
       \sum_{\substack{i,j\ {\rm in\ the\ respective\ lists}\\
               n\ {\rm in\ both\ intervals}\\x_i+y_j\in B}}u_i v_j.
\]
For each target and class set
\[
   Z_{n;d,e}=\sup_{\mathcal B}
       \left(\sum_{B\in\mathcal B}|Y_{n;d,e}(B)|^2\right)^{1/2},
\]
using arbitrary finite families of pairwise disjoint boxes
with arbitrary endpoint conventions. For a condition \(C_*\)
on the two gcds define
\[
             {\cal M}(C_*)=\sum_{n=N}^{2N}
             \left(\sum_{\substack{d,e\mid n\\C_*}}Z_{n;d,e}\right)^2.
\]
Here \(d,e\mid n\) means both divide \(n\). Either sum
may be restricted to label dyads \([A,2A),[B_1,2B_1)\)
by restricting the records.

**Theorem 1.** With [D],
\[
               {\cal M}(d\ne e)\lesssim N^{7/3}.                 \tag{2}
\]
On a fixed dyad pair, for every fixed \(\epsilon>0\),
\[
 \begin{split}
 {\cal M}({\rm all})&\ll_\epsilon
          L^C {N^{5/2}\over(AB_1)^{1/4}}+N^{7/3+\epsilon},\\
 {\cal M}([d,e]\ge X)&\lesssim
          {N^{5/2}\over X(AB_1)^{1/4}}+N^{7/3}
                 \qquad (X\ge1).
 \end{split}                                                     \tag{3}
\]
The first bound of (3) without dyad restrictions holds with
\((AB_1)^{1/4}\) replaced by \(N^{1/8}\). If every box used
in the suprema has only active pairs satisfying
\[
       \max(a,b)>\rho_n\min(a,b),\qquad
                         \rho_n=\exp((1+\log n)^{3/50}),
\]
then, without dyad restrictions,
\[
 {\cal M}({\rm all})\preceq
                         N^{19/8}\exp(-L^{3/50}/4).              \tag{4}
\]
Indeed it suffices in this case to sum dyad pairs with
\(4AB_1>N^{1/2}\exp(L^{3/50})\), and in general with
\(4AB_1>N^{1/2}\). Use the norm triangle inequality and
\(7/3<19/8\). The second line of (3) transfers in the
same way, retaining the additive \(N^{7/3}\) term and
the convention \(\lesssim\).

The absolute summation permits coefficients of modulus at most
one on the gcd classes selected after seeing \(n\). The result
does not allow unrestricted summation of absolute values over
label pairs. In particular (2) is about **two** gcds; it does
not include arbitrary subdivision by \((a,b)\).

## 2. Three types of waves

Use polynomials supported on frequencies \(1\le m\le 2N\),
always permitting a further interval on \(m\). The first type is
\[
 S_g(\theta)=\sum_{\substack{a\in I\subset[A,2A),\ g\mid a\\
                    k\in I'\subset[P,2P),\ ak\in K}}
                     u_a\Lambda(k)e(ak\theta),                  \tag{5}
\]
where all sets displayed as \(I,I',K\) are intervals,
\(N^{1/4}/2\le A\le2N^{1/3}\), \(AP\le 2N\),
and \(|u_a|\le L^C\tau(a)^C\). The other types are
\[
 \sum_{\substack{f\ll N^{127/256},\ g\mid f\\fj\in K}}
            \xi_f b(j)e(fj\theta),\quad b(j)=1\ \text{or}\ \log j;
 \qquad
 \sum_{\substack{m\ll N^{127/256},\ g\mid m\\m\in K}}
                    \xi_m e(m\theta),                           \tag{6}
\]
where \(|\xi_i|\le L^C\tau(i)^C\) and \(g\le 4N^{1/3}\).
All frequencies are multiples of \(g\); their coefficients
are divisor bounded up to fixed powers and logs. In particular
\(\int |S_g|^2\lesssim N/g\) and \(S_g\) has period \(1/g\).
Use \(S'_h,B_1\) for the other side.

For integer \(q\ge1\) put
\[
 w_g(q)=(q,g)/g,\qquad
 \lambda(\theta)=\min_{q\ge1}(q+N\|q\theta\|),\qquad Y=N^{1/3}.
\]
We call \(\lambda\le C_1 Y L^2\) low, and
\(\lambda\ge Y/10\) exterior, using a sufficiently large fixed
\(C_1\). The regions overlap.

**Lemma 2.** Each wave splits as \(S_g=D_g+E_g\) with both
parts bounded by \(|S_g|\) and periodic of period \(1/g\).
The first part has the rational envelope
\[
 |D_g(\theta)|\lesssim
     \max_{\substack{q\le 2N\\r\bmod q\ {\rm reduced}}}
       {N w_g(q)\over q(1+N\|\theta-r/q\|)}.                     \tag{7}
\]
The other part satisfies
\[
 \begin{split}
 |E_g(\theta)|^2&\lesssim N^{4/3}/g\quad\text{on the low region},\\
 \int |E_g|^4&\preceq
       \tau(g)^C{N^{5/2}\over g^2\sqrt A}\qquad\text{for (5)}.   \tag{8}
 \end{split}
\]
For (6) the first bound holds on the entire circle.
For all types, either this global pointwise bound holds or,
for \(1\le q\le 2N,\ 0<R\le 1\),
\[
 \sum_{r\bmod q}\int_{|\beta|\le R}
         |E_g(r/q+\beta)|^2\,d\beta
                \lesssim {A+q(1+NR)\over g}.                    \tag{9}
\]
Finally on the endpoint samples of [S], (21), namely
\(\theta=r/q\pm\gamma_{n'}/q\) for reduced \(r/q\),
\(q\le Q_{2N}\), \(N\le n'\le 2N\), we have
\[
          |S_g(\theta)|\lesssim
                     N^{2/3}\big(g^{-1/2}+w_g(q)\big).          \tag{10}
\]
The last bound also permits an additional bounded multiplier
of bounded total variation in the physical frequency.

**Proof.** First treat (5) by writing \(a=ga'\), using the
variable \(g\theta\) and the new parameters
\(M=\lceil N/g\rceil,\ A'=A/g\), with the same \(P\).
A nonempty wave has \(A'\ge1/2\), \(A'\le2M^{1/3}\),
\(A'P\le2M\). Its coefficients on the short labels are
bounded by \(L^C\tau(g)^C\tau(a')^C\). One may restrict
\(k\le2M\). For \(P<A'\) take \(E_g=S_g\).
Then \(|S_g|\preceq\tau(g)^C M^{2/3}\) by the divisor
sum [S], (6), and
\(\int |S_g|^2\preceq\tau(g)^C M\) by Parseval in the
rescaled variable. This proves the required bounds in
this case.

For \(P\ge A'\) use [S], (7) and (11), at scale \(M\).
Their proofs permit \(1/2\le A'\le2M^{1/3}\):
the all-numerator estimate needs only \(P\ge A'\);
in the large-value proof \(A'^{3/2}\ll\sqrt M\)
is the only comparison needed to exclude rank three. More explicitly the
ratio \(H_0^2/(T_0^2 A'^2 P)\) is at least a constant
times \((\sqrt M/A'^{3/2})T_0^2(\log M)^{2C_2}\).
The local test and the count in [S], (13)–(14) use
\(\sqrt M/V_0^2\gg A'\) up to the indicated log costs,
by the same inequality. The two rank bounds after [S],
(18) use \(A'P\ll M\) and \(A'^{3/2}\ll\sqrt M\).
If \(P\) stays bounded the trivial bound suffices instead;
in fact for \(P\le M^{1/4}\) even the crude bound on the
wave by \(O(\tau(g)^C L^C A'P)\) suffices. Thus the
large-\(P\) steps apply. Factor out the fixed power of
\(\tau(g)\) before using [S].

Take \(E_g=S_g\) where the wave exceeds twice the rational
majorant of [S], Section 3, in the rescaled variable, and
zero elsewhere. Include the factored-out coefficient bound
in the majorant. Define \(D_g=S_g-E_g\). This construction
uses only the wave with labels divisible by \(g\) and the
fixed parameters. The majorant dominates the principal
piece at **every** rational of denominator at most \(M\).
Its pullback has (7): a nearest preimage of a reduced
fraction with denominator \(s\) has reduced denominator
\(q\le gs\le2N\) and \(q/(q,g)=s\); its distance is the
old distance divided by \(g\). Thus \(|E_g|\) is bounded
by twice the absolute error in [S], (7) at any such
center. On the rescaled deep set use [S], (11), for (8).
On its complement use the minimizing denominator and [S],
(7), obtaining
\(|E_g|^2\preceq\tau(g)^C M^{4/3}\), and use Parseval.
The rescaled fourth-moment bound
\(\preceq\tau(g)^C M^{5/2}/\sqrt{A'}\) is (8).

More generally in (9) let \(b=(q,g)\), \(s=q/b\).
For \(s\le M,\ R\le1/g\), the rescaled numerator map
has multiplicity \(b\), and the Jacobian is \(1/g\).
Consequently [S], (7) costs at most
\[
     \lesssim {b\over g}\left(A/g+s(1+MgR)\right)
             \ll {A+q(1+NR)\over g}.
\]
For \(s>M\), discrete Parseval on \(s\) equally spaced
points costs \(\lesssim q M\) for the sum over all numerators
at a fixed displacement, since each rescaled frequency
class contains \(O(1)\) frequencies. For \(R>1/g\) use
periodicity and the integral bound directly. This proves
(9). At low height, use the pointwise line of [S], (7)
at a fraction of height \(q(1+N|\beta|)\ll YL^2\).
The rescaled error squared is
\(\lesssim M(A/g+s(1+Mg|\beta|))\lesssim N^{4/3}/g\).
The principal term at that fraction is
\(\lesssim Nw_g(q)/(q(1+N|\beta|))\).
For endpoint samples the height is also \(\gg Y\), proving
(10).

For the first wave in (6), choose a reduced Dirichlet
approximant \(r/q\), \(q\ll\sqrt N\), \(q|\beta|\ll N^{-1/2}\).
As in [S], Section 4, for \(q\nmid f\) a geometric sum
and partial summation give a total \(\lesssim \sqrt N\)
since \(f q|\beta|=o(1)\). The other terms require
\([q,g]\mid f\), hence cost
\[
         \lesssim {N\over [q,g](1+N|\beta|)}
                     ={Nw_g(q)\over q(1+N|\beta|)}.
\]
The same proof at the specified endpoints gives (10).
To split periodically, use the same rescaled rational
majorant as for (5): the last bound is dominated up to
subpower factors by that envelope since \(s=q/(q,g)\le M\).
In detail one may enlarge the majorant by a fixed power
of \(\max_{m\le 4N}\tau(m)\) and \(L\) for (6), then take
\(E_g=S_g\) only where the wave exceeds twice this
enlarged envelope. This gives \(|E_g|\lesssim\sqrt N\).
For the second wave in (6) take \(E_g=S_g\) by the trivial
bound. Since \(g\ll Y\), these bounds suffice. Partial
summation proves the multiplier assertion. This proves
the lemma.

## 3. Interaction of the two parts

Let \(K_N\) be either the unit point mass at zero or the
measure with density \(N/(1+N\|t\|)\). Its mass is \(O(L)\).
For nonnegative functions put
\[
 {\cal I}(A_0,B_0)=\int_{\mathbb T}\int_{\mathbb T}
              A_0(x)B_0(x+t)\,dK_N(t)\,dx .
\]
We allow further restrictions on \(x\) and \(y=x+t\)
when specified. With \(\ell=[g,h]\) we have
\[
 \begin{split}
 {\cal I}(|D_g|^2,|E'_h|^2)&\lesssim N^{7/3}/(gh),\\
 {\cal I}(|D_g|^2,|D'_h|^2;\ x\text{ or }y\text{ exterior})
                              &\lesssim N^{7/3}/\ell,\\
 {\cal I}(|E_g|^2,|E'_h|^2;\ x\text{ or }y\text{ low})
                              &\lesssim N^{7/3}/(gh).
 \end{split}                                                     \tag{11}
\]
They hold upon swapping sides. The last needs no restriction
if either residual has the global pointwise bound of Lemma 2.

The last line and the first when \(E'_h\) is globally small
follow at once from (8) and the squared norms. Otherwise
(9) remains valid for \(K_N*|E'_h|^2\) in place of
\(|E'_h|^2\), for \(R\ge 1/N\). Here the convolution is
on the circle. For shifts of length at most \(2R\) enlarge
each interval by a constant factor. For shifts of lengths
\(\asymp R'>R\) take the enlarged intervals of radius
\(O(R')\) with multiplier \(O(R/R')\), by the kernel bound
and Fubini. Sum dyadically, using periodicity for radii
of order one.

To use (7) bound the squared maximum by a sum of squares.
For each \(q\) decompose the distance by
\(1+N\|x-r/q\|\asymp T,\ 1\le T\ll N\), dyadically.
The first line of (11) now costs at most
\[
  \lesssim {N^2\over g^2 h}
       \sum_{q\le 2N}{(q,g)^2\over q^2}
       \sum_T {B_1+q T\over T^2}
                     \lesssim {N^{7/3}\over gh}.
\]
Indeed \(\sum_{q\le 2N}(q,g)^2/q\lesssim g\) by summing
over divisors of \(g\).

For the middle line put \(W(x)=(1+N\|x\|)^{-2}\).
Two bumps \(W(x-\alpha),W(y-\beta)\) have interaction
\[
        \ll {L\over N(1+N\|\alpha-\beta\|)}.                     \tag{12}
\]
In the density case, one of the two distances to the centers
or \(\|x-y\|\) is at least \(\|\alpha-\beta\|/3\);
use the supremum bound on that factor and integrate the
other two. The point mass case is immediate. At distinct
reduced centers of denominators \(q,s\), the sum of
\((1+N\|\alpha-\beta\|)^{-1}\) over the two numerators
is \(O(Lqs/N)\): nonzero circular differences are multiples
of \((q,s)/(qs)\) and have multiplicity at most \((q,s)\).
Thus distinct centers cost
\[
 \lesssim {N^2\over g^2 h^2}
       \sum_{q\le2N}{(q,g)^2\over q}
       \sum_{s\le2N}{(s,h)^2\over s}
                        \lesssim {N^2\over gh}.
\]
At identical centers of denominator \(q\), an exterior
argument gives a bump bounded by \(O(\min(1,q^2/Y^2))\).
The interaction is therefore \(O((L/N)\min(1,q^2/Y^2))\).
These terms cost
\[
 \lesssim {N^3\over g^2 h^2 Y^2}
       \sum_{q\le2N}{(q,g)^2(q,h)^2\over q}
                        \lesssim {N^{7/3}\over\ell}.
\]
Indeed summing over \(u\mid g,\ v\mid h\) costs at most
\(O(L)\) times the sum of
\(u^2v^2/[u,v]=uv(u,v)\le gh(g,h)\).
This proves (11).

## 4. The main projection

For an integrable function write
\(\widehat f(n)=\int f(\theta)e(-n\theta)d\theta\).
For fixed waves define
\[
        C_{g,h}(n)=\widehat{J_n S_{g,\le n} S'_{h,\le n}}(n)
\]
where the prefixes retain physical frequencies at most \(n\).
In (5) the coefficients and intervals are chosen before
requiring \(g\mid a\), and likewise on the other side.
For two waves (5) put
\[
       B_\ell(n)=\widehat{E_\ell E'_\ell}(n),                    \tag{13}
\]
from the same initial lists now restricted to \(\ell\mid a,b\).
Use the same deterministic choices in Lemma 2 each time the
same restriction occurs. If either wave has type (6), put
\(B_\ell=0\). Empty sums give zero.
We claim
\[
 \begin{split}
 \sum_{\substack{N\le n\le 2N\\\ell\mid n}}
          |C_{g,h}(n)-B_\ell(n)|^2
                              &\lesssim {N^{7/3}\over\ell},\\
 \sum_{n=N}^{2N}|B_\ell(n)|^2
                &\preceq {\tau(\ell)^C N^{5/2}\over
                                   \ell^2(AB_1)^{1/4}} .
 \end{split}                                                     \tag{14}
\]
The second line follows from Bessel and Cauchy with (8).
In the first line, the main coefficient depends on the
two restrictions only through their lcm. This is essential.

First omit the two physical prefixes. As in [S], Section 5,
let \(J_*\) be the complement of all the arcs drawn through
\(Q_{2N}\) with the largest parameter \(\max_{N\le n\le2N}\gamma_n\).
They are disjoint by spacing; \(J_*\) is supported in the
exterior, and \(1-J_*\) in the low region. By dyadic
decomposition on the ordered denominators and ordered
radial parameters, \(J_n-J_*\) is a sum of \(O(L^2)\)
levels each selecting one indicator in a fixed disjoint
family. All used indicators are supported in the intersection
of the low and exterior regions: they are inside a largest
arc but outside the arcs deleted at some target. Bessel
and disjointness thus charge the moving part to (11) with
the point mass at zero. The same estimates dispose of every
term containing a \(D\) factor on \(J_*\). If a wave is
of type (6), the last line of (11) also handles the two
residuals. This proves the prefix-free assertion in that case.

For two waves (5) we can now replace \(J_*\) by one on
\(E_g E'_h\), since the omitted set is low. It remains to
explain why projecting both factors costs only the first
error in (14). Write \(\Pi_\ell\) for the average over
shifts \(j/\ell\), \(j\bmod\ell\); it keeps the multiples
of \(\ell\). In any product of waves of periods \(1/g,1/h\),
when \(\ell\mid n\), the contributing frequencies on both
sides are multiples of \(\ell\). Indeed if \(g\mid m\)
and \(h\mid n-m\), then \(h\mid m\) too. This applies to
the residuals as well by their periodicity; the Fourier
coefficient of an \(L^2\) times \(L^2\) product is an
absolutely convergent convolution.

In particular
\[
       \Pi_\ell S'_h=S'_\ell+T',\qquad
                  \|T'\|_\infty\lesssim B_1.                    \tag{15}
\]
An extra frequency \(bl\) with \(\ell\mid bl\) but
\(\ell\nmid b\) must have \(l\) a power of a prime dividing
\(\ell\), or its von Mangoldt weight vanishes. There are
only \(O(L^2)\) choices per label. Likewise
\(\Pi_\ell S_g=S_\ell+T\), with \(\|T\|_\infty\lesssim A\).

In the following display write \(\simeq\) for a difference
of squared norm \(\lesssim N^{7/3}/\ell\) on the target
set in the first line of (14). We have
\[
 \begin{split}
 \widehat{E_g E'_h}(n)
    &\simeq\widehat{E_g S'_h}(n)
       =\widehat{E_g\,\Pi_\ell S'_h}(n)
       \simeq\widehat{E_g E'_\ell}(n)\\
    &\simeq\widehat{S_g E'_\ell}(n)
       =\widehat{(\Pi_\ell S_g) E'_\ell}(n)
       \simeq\widehat{E_\ell E'_\ell}(n).
 \end{split}                                                     \tag{16}
\]
Every removed rational part is paired with a residual,
so the unrestricted first line of (11) applies by Bessel.
Products with the extra terms in (15) cost in squared norm
\(\lesssim N^{5/3}\) by Parseval, sufficient since
\(\ell\le gh\ll N^{2/3}\). This alternating order avoids
any unrestricted product of two rational parts near zero.
It proves the prefix-free first line of (14).

## 5. Restoring the physical prefixes

Expand each prefix as the full wave minus its upper tail.
A single tail on \(S_g\) gives at \(n\) the coefficient
of \(S_g P_-(J_n S'_h)\), where \(P_-\) keeps frequencies
\(-2N,\ldots,-1\): the complementary frequency is negative
exactly when the original one exceeds \(n\).
On a moving disjoint level with masks \(J_i\), Bessel
charges the squares to
\[
       \int |S_g|^2\sum_i |P_-(J_i S'_h)|^2 .
\]
By Cauchy against the absolute projection kernel and
disjointness, the sum inside the integral is at most
\[
       O(L)\, K_N*\left({\bf1}_{\cup_i\{J_i=1\}}
                                         |S'_h|^2\right)
\]
using the density version. The support condition in Section 4
gives the desired bound by (11). For \(J_*\), on the set
\(\lambda(x)<Y/10\) use \(P_-(J_*S'_h)\) as it stands,
and on the complementary set use
\(-P_-((1-J_*)S'_h)\), since \(S'_h\) has only positive
frequencies. In either case one argument in (11) is low
and the other exterior. Thus each single tail costs
\(\lesssim N^{7/3}/\ell\), without a fourth-moment loss
for two large residuals. The other side is identical.

For completeness, in the **double tail** estimate of [S],
Section 5, we detail the changes necessary to save
\(1/\ell\). For both \(m,m'>n\), the offset
\(h_0=m+m'-n\) is at least \(N\), and the integral equals
a signed sum of endpoints
\[
       {e(h_0(r/q\pm\gamma_n/q))\over 2\pi i h_0},\qquad
                       q\le Q_n,\quad r\bmod q\ {\rm reduced}.
\]
Use one dyadic grid starting at zero through \(2N\). In
the smallest interval containing \(n,m\) place these in
its left and right children, respectively, of length \(R_1\).
Do the same with \(m'\) and \(R_2\). Fix the lengths,
assuming \(R_1\le R_2\) by symmetry; the right intervals
\(I,I'\) are fixed on disjoint blocks of targets of length
\(R_1\), clipped to the target range. For
\(D\le q<2D,\ q\le Q_{2N}\), set
\[
                      Z=\min(R_1,\lceil N^{2/3}D\rceil).
\]
As in [S], (25), there are \(O(L^2N/Z)\) target subsets on
which the sum of squares **per subset** costs, up to logs,
at most the supremum
\[
 {Z+D^2\over N^2}
       \sum_{q,r}^{*}|S_{g,I}^*(\theta_{rq})
                      S_{h,I'}^{\prime *}(\theta_{rq})|^2,\qquad
            \theta_{rq}=r/q\pm\gamma_*/q.                       \tag{17}
\]
Here \(\gamma_*\) is the parameter at a representative
target and the stars on the waves denote bounded multipliers
of bounded variation. To recall the reduction, cut the
blocks to lengths at most \(Z\), splitting at jumps of
the base-two floor. The parameter variation is
\(O(L^2 D/N)\); splitting into \(O(L^2)\) more pieces
ensures \(|\gamma_n-\gamma_*|\le D/N\). Expand the residual
phase by its absolutely summable Taylor series after
normalizing \(m,m',n\) by \(2N\) and the parameter change
by \(D/N\). Separate \(1/h_0\) by the integral in [S],
Section 5, with the largest target in the piece as pivot;
its total mass costs \(1/N\) and the physical factors
have bounded variation. For each sign the shifted fractions
have spacing \(\gg D^{-2}\), since
\(\gamma_*D=o(1)\). The dual additive large sieve on the
containing target interval gives (17) after decomposing the
moving denominator prefix dyadically; at a fixed block
length the denominator blocks are disjoint.

Put \(\sigma_g(q)=g^{-1/2}+w_g(q)\). The divisor sums
from Section 3 imply
\[
 \sum_{q<2D}\sigma_g(q)^2\lesssim D/g,\qquad
 \sum_{q<2D}\sigma_g(q)^2\sigma_h(q)^2\lesssim D/\ell .         \tag{18}
\]
For \(Z\ge D^2\), (10) and (18) bound the summed product
in (17) by \(\lesssim D^2 N^{8/3}/\ell\).
Over the pieces the cost is
\(\lesssim D^2 N^{5/3}/\ell\lesssim N^{7/3}/\ell\).
For \(Z<D^2\) one has \(Z=R_1\). Bound the square of the
shorter wave by \(O(R_1)\) times the sum of the squared
frequency coefficients on \(I\). Over the pieces those
coefficient sums total \(\lesssim N/g\), since the right
intervals are disjoint before logarithmic subdivision.
Apply (10) and the first part of (18) to the other side.
The result costs
\[
       \lesssim {D^4\over N^2}\,{R_1 N\over g}\,{N^{4/3}\over h}
                       \lesssim {N^{7/3}\over gh}.
\]
The length and dyad choices cost logs. This proves (14).

## 6. Exact gcds and the box norm

Fix \(d,e\) and temporarily fix the label dyads.
We first treat any fixed separated pair of waves, meaning
that each factor has coefficients depending only on its
own side. The coefficients can depend on the desired class
\(d,e\), but not on the divisors introduced by inversion
below. The exact gcd restrictions use
\[
     {\bf1}_{(a,n)=d}={\bf1}_{d\mid n}
          \sum_{\substack{d\mid g,\ g\mid n\\g\mid a}}\mu(g/d).
\]
Here \(g\mid a\) is always imposed before collecting a wave
as in (6); the resulting coefficients may depend on \(g\)
for (6). There is no main term for such a pair in (14).
For (5) the restriction is precisely the displayed short-label
restriction and does not change its initial list.

Apply (14) for \(d\mid g,\ e\mid h\) with \(\ell=[g,h]\).
The coefficient of the common term \(B_\ell\), when
\(\ell\mid n\), is
\[
 \sum_{\substack{d\mid g,\ e\mid h\\[g,h]=\ell}}
           \mu(g/d)\mu(h/e)
       ={\bf1}_{d=e,\ d\mid\ell}\mu(\ell/d),                     \tag{19}
\]
interpreted as zero when \(d\nmid\ell\).
Indeed, summing the left side over \(\ell\mid v\) gives
\({\bf1}_{v=d=e}\), then use Möbius inversion. This
identity uses all divisors: if a restriction exceeds the
label range its term is zero and its common term is also
zero. Thus every main term cancels for \(d\ne e\).

We give details on passing (14) to the records to avoid
a dependence on the number of boxes. The two norm bounds
(square roots of (14)) persist, with logarithmic factors,
on the following linear tests: for any fixed class and
divisors \(g,h\), allow the sums of records and their
intervals, all cuts in (1), and disjoint boxes with a
quadratic norm over the pairs \((n,B)\), restricting to
\(\ell\mid n\). For the first bound we mean the difference
from the assembled main terms. Although our choice of
\(E_\ell\) is not linear in the input wave, the assembly
can be made **identically for every pair with the same
lcm**, as follows.

First use a single Fourier twist in the record vectors,
so the box factors are replaced by \(\exp(iu\cdot(x_i+y_j))\).
As in [S], Section 6, each comparison of polynomial-length
lists separates into products of modulus at most one with
total cost \(O(L)\): rank the two lists together with
ties in the required order, and use the discrete Fourier
series of an interval of rank differences in a cyclic
group of more than twice the rank range. The sum of the
coefficient moduli is logarithmic by the geometric sum.
A comparison between two local indices can likewise be
separated by ranking the lists, or by the common-prefix
sign averaging rule of [S]. Use this for the record
intervals and label bounds, and the short exclusion
\(k\le U_n\) in the von Mangoldt terms. For the bilateral
weight use [S], (26):
\[
  R_n(a,\cdot)=\Lambda-\Lambda_{\le d_{n,a}}
        -\mu_{\le d_{n,a}}*\log+
                 \mu_{\le d_{n,a}}*\Lambda_{\le d_{n,a}}*{\bf1}.
\]
In the two terms with a free progression use the cut
\(a i^2\le P_n\), and also \(a j^2\le P_n\) for the
additional truncated factor, imposing \(f\le P_{2N}\)
on the true support before separating. Here \(f=ai\)
or \(aij\), and \(g\mid f\). The short corrections use
the second wave of (6), since \(a d_{n,a}\le P_n\)
and \(aU_n\ll N^{127/256}\); impose these fixed upper
supports via \(P_{2N},Q_{2N}U_{2N}\), respectively, before
rank separation. For the free terms correct
\(k\le U_n\) separately by this same compact type.
All coefficients remain divisor bounded up to fixed powers
and logs by counting factorizations. These are the
reductions in [S], Section 6; the physical prefixes in
(14) have not been separated. Choose all ranks and
separations on the full lists **before** the auxiliary
conditions \(g\mid a,h\mid b\). In (5) use identical
dyads and full lists even if some restricted entries vanish.

For clarity we recall the disjoint-box transfer. In the
fixed class take dual coefficients with
\(\sum_{n,B}|c_{n,B}|^2=1\) globally. Replace each distinct
coordinate value of the grid of record sums by its
half-open nearest cell, with a bounded outer extension
of length one at the two ends. Represent each nonempty
box by its product of corresponding cells. These products
remain disjoint, since an intersection would give a
common grid point in the original boxes. Let \(f_n\)
be the sum of their indicators times \(c_{n,B}\).
For mixed first differences in the coordinate set \(J\),
with steps \(r_j>0\), in dimension \(m_0\) one has
\[
     \sum_n\|\Delta_J f_n\|_2^2
                  \ll L^{m_0-|J|}\prod_{j\in J}r_j.
\]
This follows by bounding translated overlap by \(2^{|J|}\)
and each one-coordinate symmetric difference by \(2r_j\).
As in [S], Section 6, convolve with a fixed smooth unit
bump scaled to radius \(N^{-C-2}\) in each coordinate;
this preserves every value on the grid. For the resulting
functions,
\[
           \int\left(\sum_n|\widehat f_n(u)|^2\right)^{1/2}
                     du\preceq 1                               \tag{20}
\]
using the Euclidean Fourier transform. Indeed split into
unit and dyadic frequency cells in each coordinate.
For each high coordinate choose a step inverse to the
frequency scale so that the difference multiplier is
bounded away from zero there. Apply Plancherel and Cauchy
on the cell, then use rapid decay from the bump above
\(N^{C+2}\). This proves (20).

Fourier inversion now assembles each common term by
integrating the already separated terms at the same
twist \(u\), with the same box multipliers for each
\(g,h\) of that lcm. Equivalently, use the smoothed
indicator of each individual box in this construction
before dualizing. The integrands are measurable: the
choices of residuals in Section 2 are made by fixed
inequalities in measurable functions. All these integrals
converge absolutely at fixed \(N\). Cauchy in \(n\), (20)
and the norm triangle inequality give the claimed transfer
separately for the errors and common terms. In particular,
(19) still applies. Empty families are harmless, and one
can take a maximizing family for each target since only
finitely many assignments on the grid matter.

For the errors use Cauchy at each \(n\) over all classes and
divisors. There are at most \(\tau(n)^4=N^{o(1)}\) choices.
Thus their total squared norm in the statement is
\[
       \lesssim N^{7/3}
           \sum_{g,h\ll Y}{\tau(g)\tau(h)\over [g,h]}
                                        \lesssim N^{7/3};
\]
group by \(\ell\le O(Y^2)\), with at most \(\tau(\ell)^2\)
pairs. This proves (2) on the dyads. For the surviving
terms use the triangle inequality in the quadratic norm,
including the sum over \(d=e\mid\ell\). Their norm is at most
\[
        \preceq {N^{5/4}\over(AB_1)^{1/8}}
                    \sum_{\ell\ll Y}{\tau(\ell)^{C+1}\over\ell}
                       \preceq {N^{5/4}\over(AB_1)^{1/8}}
\]
by [S], (6). This gives the first line of (3). Alternatively
on \([d,e]\ge X\) use Cauchy with a divisor loss at each
target and sum the squares over \(\ell\ge X\), gaining
\(1/X\) by \(\sum_{\ell\ge X}\ell^{-2}\ll 1/X\).
This proves the second line. Summing dyads completes
Theorem 1.

## 7. Moving marking and actual amplitudes

The application of (4) is to the original separated
integrals, with either choice of long weight, after applying
any combination of the unmarked-label and amplitude tests
of Note 61. In its notation
\[
      \alpha_n(a)=-\sum_{r\mid a,\ r\le U_n}\mu(r).
\]
For fixed \(0<\eta<1\), positive integer \(k_0\), mark a
label if it occupies \(2k_0\) bands with pairwise index gaps
at least three. Band \(j\) is occupied when a prime \(p\mid a\),
\(p\nmid n\), satisfies
\[
 \begin{split}
  0\le j&<\left\lfloor(1/2-\eta/4)\log_2\log n\right\rfloor,\\
  2^j(\log n)^{\eta/8}&<\log p
                          \le 2^{j+1}(\log n)^{\eta/8}.
 \end{split}
\]
Here \(\eta\) denotes the band parameter, not the slack
in an amplitude threshold. For a fixed exact gcd \(d\)
the condition \(p\nmid n\) is precisely \(p\nmid d\).
Every stated band comparison changes at most once as \(n\)
increases, per index and prime. Thus a label list for
this \(d\) can be divided into \(O((1+\tau(a))L^2)\)
successive intervals on which both its marking status
and its entire short weight are fixed, using also the
events \(n=r^{16}\) for \(r\mid a\). This is within the
record bounds. The same argument works on the other side.

Take the nonzero short weights as the coefficients,
discarding unwanted intervals, and include as coordinates
\[
 \log a,\quad\log b,\quad\log(b/a),\quad
 \log|\alpha_n(a)|,\quad \log|\alpha_n(b)|,\quad
                  \log|\alpha_n(a)\alpha_n(b)|.
\]
Each is a sum of one coordinate per side, with zero
allowed on a side. Spacing follows from integer cross
products and the divisor bound. The two strict orientations
of separation and any individual and product amplitude caps
are boxes. The caps may depend on the target and the class.
In particular, for \(X_n\) equal to either of the **clipped
deep** sums in Note 61, (3), with its original choices of
parameters, we get
\[
      \sum_{n=N}^{2N}|X_n|^2\preceq
                      N^{19/8}\exp(-L^{3/50}/4),                 \tag{21}
\]
where one may simply take zero at odd targets. Use the two
orientations separately, then the triangle inequality.
The contribution with unequal gcds, even summed absolutely
between such classes, instead has bound
\(\lesssim N^{7/3}\) for the squared norm, by (2).
This step never invokes a pointwise clipping error.
A merely logarithmic pointwise comparison would not
suffice for (21).

## 8. Dependencies and limits

* [S] Research note 64, revision 1, *A scale-weighted mean
  square for the signed B22 integrals*, frozen Markdown
  SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f.
  We use its Sections 2–3 for the logarithmic local and
  large-value estimates, and its Sections 5–6 for endpoint
  and disjoint-box techniques. The underlying lattice
  argument is that of Zhou, Zou, Yang, Miao and Yang,
  Hexagon 2612.01454v1, Lemma 3.2. We do not improve
  their ordinary binary Goldbach exponent.
* [D] The external primitive Dirichlet critical-line theorem
  in OpenAI family 384, at commit
  0a7d702ba75db81ba09de7600adeefcd637588c1,
  including conductor one, as specified in [S], Section 7.
  This external theorem is used, not rebuilt. Its independent
  verification does not cover the present paper argument.
* Note 52 treated the pointwise transfer for a **three**-gcd
  screen with different error and mask specifications.
  Note 61 treats pointwise actual-amplitude clipping after
  marking, drawing on the upstream marked reduction. Here
  the marking rule is an allowed test, without invoking
  the marked deletion. The upstream tasks are the bilateral
  split (PR 9933) and the separated mean square (PR 9996).

The new saving in (2) concerns unequal target gcds only;
the class \(d=e=1\) is included in (4), not (2). Even on
the unequal classes (2) is an aggregate bound, not an
all-target estimate. No assertion about a count of
integers without prime representations or about the
physical prime-pair sum is made.


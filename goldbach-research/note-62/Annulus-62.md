# Enlarging the deleted arcs in the two signed B22 integrals

**Research note 62.** 15 December 2026 UTC. AI-assisted paper draft.
We estimate an additional rational arc system for each target,
with the original signs, both sharp product cuts, and the moving
Vaughan cutoffs. The new denominator can be any fixed power below
\(2/5\). We use no marked deletion and no zero hypothesis or
Dirichlet critical-line theorem. We do use the classical Weyl
bound of Petrow and Young. The complement of the enlarged arcs
is not estimated here.

## 1. Statement

Write \(e(x)=\exp(2\pi i x)\). On the circle with Lebesgue
measure of mass one let
\[
 W(D,B)=\bigcup_{1\le s\le D}\ \bigcup_{r\bmod s}^{*}
       \{\theta:\|\theta-r/s\|\le B/(sn)\}.
\]
A star here means reduced residues. In particular the arc at zero
counts once. Let \(n\) be a large even integer and put
\[
 \begin{split}
 U&=\lfloor n^{1/16}\rfloor,\quad Q=\lfloor n^{1/3}\rfloor,\quad
 H=256Q\lfloor\log_2(n+2)\rfloor^2,\qquad W=W(Q,H),\\
 1/3&<\kappa<2/5,\qquad K=\lfloor n^\kappa\rfloor,\qquad
 W'=W(K,K),\qquad \mathcal A=W'\setminus W .
 \end{split}                                                     \tag{1}
\]
For fixed \(\kappa\) and large \(n\), \(K>H\); the arcs in
\(W'\) are disjoint since \(2K^2<n\). On both sides retain
the label range \(n^{1/4}<a\le Q\) and the weight
\[
 \begin{split}
 \alpha(a)&=-\sum_{d\mid a,\ d\le U}\mu(d),\qquad
 d_a=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\right\rfloor,\\
 F_a^R(\theta)&=\sum_{U<l\le n/a}R(a,l)e(al\theta),\\
 R(a,l)&=\Lambda(l)\quad\text{or}\quad
 V(a,l)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(l).
 \end{split}                                                     \tag{2}
\]
Here \(\mu,\Lambda\) are the Möbius and von Mangoldt functions,
and \(*\) is Dirichlet convolution. In particular both Vaughan
thresholds are strict. Use the same ranges and definitions on
the other side, with \(b,R'\) in place of \(a,R\).

**Theorem 1.** Impose arbitrary intervals on \(a,b,\log(b/a)\),
with either endpoint convention, or a bounded disjoint union
of such tests. Call the resulting gate \(\mathcal B\). For
independent choices of \(R,R'\) in (2),
\[
 \left|\sum_{a,b:\mathcal B}\alpha(a)\alpha(b)
     \int_{\mathcal A} F_a^R(\theta) F_b^{R'}(\theta)
                                  e(-n\theta)\,d\theta\right|
                  \ll_\kappa n^{1-c_\kappa},\qquad c_\kappa>0.    \tag{3}
\]
The constant can also depend on the number of gates.
All intervals may depend on \(n\).

In particular in both original separated deep integrals, with
\[
             |\log(b/a)|>(1+\log n)^{3/50},
\]
one can replace \(\mathbb T\setminus W\) by
\(\mathbb T\setminus W'\) up to this power error, on every
sufficiently large even target. All offsets are included. This
is an estimate of signed contributions, not of their absolute
mass. The extension is a change to the arc mask only: the label
cap and (2) are unchanged. The corresponding \(o(n)\) assertion
on the new complement is equivalent to the original one and
is still open. No further amplitude or profile filters are
imposed in (3).

The earlier lattice comparison (Note 51, Theorem 1 and
Corollary 2) uses \(W\), not \(W'\). Note 61 controls amplitude
tails, again on the original mask. We build on their character
decompositions. To go beyond \(1/3\) we use an extra spacing
factor for conductors with a forced divisor, and switch from a
fourth to a second moment on the short side precisely when the
long-side large sieve becomes costly. At small reduced denominators
we need cancellation on just the added arcs. This avoids a
principal-character term at low height.

## 2. Splitting the gates

Use \(\lesssim\) to suppress \(n^{o(1)}\) factors, equivalently
allowing an arbitrarily small fixed positive power of \(n\)
with an implied constant depending on it. We take
\[
 \varepsilon=\min\{10^{-7},(2-5\kappa)/1000\},\qquad
 \sigma=\varepsilon/10,\qquad \rho=10^{-5}.
                                                                    \tag{4}
\]
Polylogarithmic factors and all fixed divisor functions on
polynomial ranges are harmless. At \(s\) put
\[
 k_0=(s,n),\quad q=s/k_0,\quad
 I_s=\{\beta: |\beta|\le K/(sn),\
                  s>Q\ \text{or}\ |\beta|>H/(sn)\}.
\]
The word high means \(q>n^\varepsilon\), low means its
complement. This classification is by the reduced denominator
of the **target phase**, not the original denominator \(s\).

We use the following comparison device (Note 51, Section 2).
If a multilinear bound holds after arbitrary separate coordinate
restrictions, it holds up to \(O(\log n)\) for one further
comparison of a function of one coordinate with a function of
another. The lists have polynomial size. Rank their values on a
common scale, resolving equalities as required. Sum over the
first differing binary digit with prescribed bits; insert equality
of the preceding prefixes as the expectation of the product of
two signs from the same independent fair-sign list indexed by
prefixes. After fixing the signs each factor is a difference of
two indicators. This works on every initial rectangle and
therefore iterates a bounded number of times.

Split the labels and long variables into dyads
\(a\in[A,2A),\ l\in[X,2X)\) and \(b\in[B,2B),\ l'\in[X',2X')\).
Only dyads meeting the original bounds are used, so \(AX\le n\)
and similarly \(BX'\le n\). The contribution with \(AX<n^{1-\sigma}\)
or \(BX'<n^{1-\sigma}\) is
\(\lesssim n^{1-\sigma/2}\): use the comparison device for the
ratio test, then Parseval on the full circle and Cauchy on the
chosen arcs. Each product coefficient is \(\lesssim1\) by
divisor bounds even with arbitrary label restrictions. Henceforth
\[
 N=AX,\quad N'=BX',\qquad n^{1-\sigma}\le N,N'\le n,
                     \qquad X,X'\ge n^{2/3-\sigma}.               \tag{5}
\]
The short endpoints satisfy \(A,B\gg n^{1/4}\) and \(A,B\le Q\).

On the high part we may work immediately with rectangular waves
\[
  S(\theta)=\sum_{a\in[A,2A)}u_a
              \sum_{l\in[X,2X)}z_l e(al\theta),\qquad
                    |u_a|,|z_l|\lesssim1,                        \tag{6}
\]
and an independent second wave \(S'\). Indeed separate the ratio
test and each product cutoff by the comparison device. For
\(V\), regard \(l=ijh\) as indexed by the single long coordinate
\((i,j,h)\) with weight \(\mu(i)\Lambda(j)\). Separate
\(d_a<\min(i,j)\) by one more comparison. On any resulting
rectangle collecting the indices by product \(l\) gives an
allowed \(z_l\). The choices need not agree on the two sides.
This separation is **not** used on the low part, where we will
need \(u_a\) to be the actual \(\alpha(a)\) on an interval.
There we justify the requisite rectangles in Section 6.

## 3. A common-divisor hybrid sieve

For \(l\asymp Z\), \(D_\chi(t)=\sum_l c_l\chi(l)(l/Z)^{it}\),
\(T\ge1\), and \(1\le v\le F\), we use
\[
 \begin{split}
 \sum_{\substack{f\le F\\v\mid f}}\sum_{\chi\bmod f}^{*}
     \int_{-T}^T|D_\chi(t)|^2dt
       &\ll (Z+F^2T/v)\sum_l|c_l|^2,\\
 \sum_{\chi\bmod f}\int_{-T}^T|D_\chi(t)|^2dt
       &\ll (Z+fT)\sum_l|c_l|^2 .
 \end{split}                                                     \tag{7}
\]
The character star means primitive, including conductor one.
In the first inequality expand primitive characters by their
Gauss sums and enlarge to all characters after expansion.
Orthogonality gives an upper bound by the sum of squared
additive waves on the reduced fractions of those denominators
(the factor \(\varphi(f)/f\le1\) may be dropped). Distinct
such fractions have circle distance at least \(v/F^2\):
the cross difference, even after subtracting an integral
multiple of the denominator product, is divisible by \(v\).
Thus on a consecutive interval of length \(Y\) the additive
large sieve has cost \(O(Y+F^2/v)\). For one modulus
orthogonality and Cauchy instead give \(O(Y+f)\).

For completeness, Plancherel with a box of width \(1/T\)
majorizes each time integral by a constant times \(T^2\)
times the integral in \(w\) of the squared modulus restricted
to \(w<\log l\le w+1/T\); the Fourier transform of the box
has modulus \(\gg1/T\) on \([-T,T]\) in angular units.
Use \(Y\ll1+Z/T\), then each term is counted over length \(1/T\).
This proves (7), including its version with the time integral
over the line weighted by \((1+|t|/T)^{-b}\) for fixed \(b>1\)
by dyadic summation. All statements allow arbitrary support
within the indicated dyad.

## 4. Primitive blocks and nonunits

Use dyads \(s\asymp S_0,\ q\asymp R_0\) and fix \(k_0\mid n\).
Write \(T=1+K/S_0\), \(w_T(t)=(1+|t|/T)^{-20}\). For
\(f\mid s,\ m=s/f\), let \(C_{s,f}(\beta)\) have as entries the
Fourier coefficients of \(r\mapsto S(r/s+\beta)\) at characters
of conductor \(f\), using normalized measure on the units
modulo \(s\). Use unnormalized counting norms for the resulting
coefficient vectors. For \(1\le p\le2\) put
\[
 B_{s,f,p}=\sqrt{\varphi(s)}
       \left(\int_{I_s}\|C_{s,f}(\beta)\|_p^2d\beta\right)^{1/2}.
\]
For \(gh\mid m\) and primitive \(\chi\bmod f\) write
\[
 \begin{split}
 A_\chi(t)&={g\over A}
       \sum_{\substack{g\mid a\\(a/g,m/g)=1}}
            u_a\chi(a/g)(a/A)^{it},\\
 Z_\chi(t)&={h\over X}
       \sum_{\substack{h\mid l\\(l/h,m/(gh))=1}}
            z_l\chi(l/h)(l/X)^{it}.
 \end{split}                                                       \tag{8}
\]
The dyads are implicit. Ignore empty terms, in particular
\(g>2A\) or \(h>2X\). We suppress dependence on \(m,g,h\).
For \(j=2,4,\infty\), \(1/p_j=1/2+1/j\), set
\[
 \begin{split}
 U_j&=\left\|\sup_{t\in\mathcal T_s}
                      w_T(t)^{1/4}|A_\chi(t)|\right\|_{\ell^j_\chi},\\
 V_f^2&=\sum_{\chi\bmod f}^{*}\int_{\mathbb R}
                             w_T(t)^{1/2}|Z_\chi(t)|^2dt.
 \end{split}
\]
The symbol \(V_f\) is a norm, unrelated to the weight in (2).
Take \(\mathcal T_s=\{|t|\le n^{1/1000}T\}\), further excluding
\(|t|\le n^{1/10}\) if \(s\le n^{1/5}\).

We have
\[
             B_{s,f,p_j}\lesssim
       \sqrt{N/m}\sum_{gh\mid m} U_j V_f+n^{-90}.                \tag{9}
\]
To check the arithmetic, split first by \(g=(a,s)\), then
\(h=(l,s/g)\). The rational phase has denominator
\(d'=s/(gh)\) with unit argument \(r(a/g)(l/h)\).
The Fourier coefficient vanishes unless \(f\mid d'\), by
averaging on the kernel of reduction to the units modulo \(d'\).
Otherwise changing variables gives the factors
\(\chi(a/g)\chi(l/h)\) and a Gauss factor of modulus at most
\(\sqrt f/\varphi(d')\). Indeed for a primitive character
lifted to \(d'\) the unnormalized Gauss modulus is zero
unless \(d'/f\) is squarefree and prime to \(f\), and is then
\(\sqrt f\); this follows by inclusion-exclusion on the extra
primes and summing the lifts. The conditions at \(f\) are
enforced by character zeros, giving exactly (8). Crucially
the remaining coprimality tests are independent of \(f\) at
fixed \(m,g,h\). The normalizing factors in (8) change the
Gauss bound to \(\lesssim N\sqrt f/s\).

Here are details of the time step in (9). For
\(\lambda=N\beta,\ |\lambda|\le T\), choose a smooth compactly
supported \(\psi\) equal to 1 on \([0,\log4]\) and invert
\(\psi(u)e(\lambda e^u)\) at \(u=\log(al/N)\). Its transform is
\[
             G(t,\lambda)=\int\psi(u)e(\lambda e^u)e^{-itu}du .
\]
The new product is \(A_\chi(t)Z_\chi(t)\).
If \(|t|>n^{1/1000}T\), the kernel decays as \(O_J(|t|^{-J})\)
for every fixed \(J\), by repeated nonstationary integration
by parts. For \(s\le n^{1/5}\) we also have on \(I_s\)
\[
             |\lambda|>{NH\over sn}\gg n^{1/3-1/5-\sigma},
\]
so that for \(|t|\le n^{1/10}\) the same argument gives
\(O_J(|\lambda|^{-J})\). Trivial bounds on (8) and a sufficiently
large \(J\) absorb these exclusions into \(n^{-90}\), even after
the indicated sums and normalizations.

For the remaining \(t\) the squared \(L^2_\beta\) norm of the
inverse integral with input \(P(t)\) restricted to
\(\mathcal T_s\) is at most
\[
             {C\over N}\int_{\mathcal T_s}w_T(t)|P(t)|^2dt.       \tag{10}
\]
Indeed for \(|t|\le C_0T\) extend the \(\lambda\) integral to
the line and use Plancherel in \(\lambda\), changing variable
\(z=e^u\) on a compact subinterval of \((0,\infty)\), then
Plancherel in \(u\); the weight here is bounded below. For
\(|t|>C_0T\) with \(C_0\) large enough, Cauchy with \(w_T\)
and the bound \(O(|t|^{-20})\) for the kernel suffice, even
integrating over length \(2T\). Use \(P=A_\chi Z_\chi\).
By Minkowski put \(L^2_\beta\) inside \(\ell^{p_j}\),
then apply (10) and Hölder with \(j,2\) on the character list.
Since \(\varphi(s)f/s^2\le1/m\), this proves (9).

The short-side bounds are
\[
 \begin{split}
 U_\infty&\lesssim1,\\
 U_2&\lesssim(1+fTg/A)^{1/2}\ll(1+K/A)^{1/2},\\
 U_4&\lesssim(1+fTg^2/A^2)^{1/4}\ll(1+Km/A^2)^{1/4}.
 \end{split}                                                       \tag{11}
\]
Use the trivial estimate for the first. For the others,
bound the supremum on each unit interval by integrals of
the corresponding powers of the polynomial and its first
derivative, using comparability of the time weights.
For the second moment use (7) at this single modulus on
length \(A/g\), and for the fourth use it on the squares,
of length scale \((A/g)^2\). Before normalization coefficients
are \(\lesssim1\) by divisor bounds, also for derivatives
since \(\log(a/A)\) is bounded. Finally \(fT\ll K/m\)
and \(g\le m\).

On the long side fix also \(m,g,h\). Summing over the
admissible \(s=mf\) in the dyads at this fixed \(k_0\), we get
\[
          \sum_f V_f^2\lesssim
             1+{(S_0/m)^2T h\over vX}
                 \ll 1+{R_0 K\over X},\qquad
                   v={k_0\over(k_0,m)}.                          \tag{12}
\]
Indeed \(v\mid f\), \(f\le2S_0/m\), and (7) applies with
the **same** coefficients on length scale \(X/h\). Then
\(h\le m,\ S_0T\ll K,\ S_0/k_0\asymp R_0\). Without the
common divisor in (7) the last bound would lose uniformity
when \(s\) and \(n\) have a large common factor.

In particular set \(E=1+R_0K/X\). If \(U_j\lesssim D_j(m)\)
uniformly in \(g,h,f\), then for any set of \(m\)'s,
\[
  \sum_s\ \sum_{\substack{f\mid s\\m=s/f\ \text{in set}}}
       B_{s,f,p_j}^2
     \lesssim nE\sum_{\substack{m\le2S_0\\m\ \text{in set}}}
                          {D_j(m)^2\over m}+n^{-100}.             \tag{13}
\]
This follows from (9) by Cauchy over \(gh\mid m\), then (12);
all divisibility multiplicities are \(\lesssim1\). We work
within the fixed dyads and \(k_0\) until the last summation.
There are only \(\lesssim1\) choices of these parameters.

## 5. The high part

At modulus \(s\) the normalized pairing matrix on the character
list has entries
\[
  {1\over\varphi(s)}\sum_{r\bmod s}^{*}
                     \chi(r)\chi'(r)e(-nr/s),                    \tag{14}
\]
with characters lifted to \(s\). The \(\ell^2\) operator norm
is one by Parseval on the units. An entry vanishes unless the
product character descends to the units modulo \(q\), and
its conductor \(c\) then divides both \(q\) and
\([f,f']=s/(m,m')\), where brackets mean lcm. By the Gauss
bound at \(q\) the entry is \(\lesssim\sqrt c/q\), since
\(n/k_0\) is a unit modulo \(q\). For each block pair, an
\(\ell^p\to\ell^{p/(p-1)}\) operator bound on (14)
multiplies \(B_{s,f,p}B'_{s,f',p}\) to bound its contribution,
using Cauchy in \(\beta\) and the fact that the remaining
target phase has modulus one. For \(p=1\) use \(\ell^\infty\)
on the output. Summing products over the two conductors at
each \(s\) costs at most divisor factors in addition to
Cauchy over \(s,f\) and \(s,f'\).

First assume \(R_0K\le\min(X,X')\), so both long-side
costs in (13) are bounded. Put \(b_0=\varepsilon/10\)
and discard blocks with \((m,n)>n^{b_0}\) on either side.
Their squared \(\ell^2\) energy is \(\lesssim n^{1-b_0}\) by
(11), (13) with \(j=\infty\), and
\[
             \sum_{\substack{m\le2K\\(m,n)>n^{b_0}}}{1\over m}
        \ll\sum_{\substack{d\mid n\\d>n^{b_0}}}
                   {1+\log(2K)\over d}\lesssim n^{-b_0}.         \tag{15}
\]
The full energy is \(\lesssim n\), so the cost is
\(\lesssim n^{1-b_0/2}\) by the norm-one bound.

For the other blocks \(m/(m,n)\) and \(m'/(m',n)\)
both divide \(q\) as \(m,m'\mid s\). Consequently
\[
  m,m'\le q n^{b_0},\qquad [m,m']\le q n^{2b_0},\qquad
       q/c\ge{(m,m')\over ((m,m'),k_0)}
                                    \ge (m,m') n^{-b_0}.
\]
The last two inequalities for \(c\) concern nonzero entries,
using \(c\mid(q,s/(m,m'))\). Interpolating the entry bound
with the norm-one bound gives
\[
        \|\mathcal M_{f,f'}\|_{4/3\to4}
                       \lesssim \left({n^{b_0}\over
                                          q(m,m')}\right)^{1/4} . \tag{16}
\]
Use \(j=4\) in (9), (11). Since \(K/A^2,K/B^2\ll n^{-1/10}\),
the fourth power of (16) times the two short-side bounds
to the fourth power is
\[
 \lesssim {n^{b_0}(1+m n^{-1/10})(1+m'n^{-1/10})\over q(m,m')}
 \ll n^{b_0}\big(q^{-1}+n^{b_0-1/10}+n^{2b_0-1/5}\big).
                                                                    \tag{17}
\]
This saves a fixed power because \(q>n^\varepsilon\). More
explicitly, divide each \(B_{s,f,4/3}\) by
\((1+m n^{-1/10})^{1/4}\) and likewise on the other side.
The sum of squares of each normalized list is \(\lesssim n\)
by (9), (12), or the weighted version of (13).
Apply Cauchy as above with (17). This proves the high estimate
in the first regime.

If \(R_0K>\min(X,X')\), use the entry bound
\(\lesssim R_0^{-1/2}\) in (14) directly with \(p=1\),
and (11), (13) with \(j=2\) and all blocks. The squared
contribution divided by \(n^2\) is
\[
 \lesssim {1\over R_0}(1+K/A)(1+K/B)
                  (1+R_0K/X)(1+R_0K/X').                       \tag{18}
\]
Here \(A,B\le Q<K\). If \(R_0K\ge\max(X,X')\), (18) is
\[
        \lesssim {R_0 K^4\over AX\,BX'}
                   \le n^{5\kappa-2+2\sigma}.
\]
If only the \(X\) factor is active, it is
\(\lesssim K^3/(AX\,B)\ll n^{3\kappa-5/4+\sigma}\), and the
other case is symmetric. Both powers are strictly negative.
This completes the high proof with arbitrary rectangular
coefficients (6), and hence, by Section 2, with the original
cuts. The first of these last two bounds explains the restriction
\(\kappa<2/5\) in this argument; it is not an impossibility
claim at or above that exponent.

## 6. A low-denominator grid with the actual cutoffs

Now \(q\le n^\varepsilon\), so there are at most
\(\tau(n)n^\varepsilon\) denominators \(s\), regardless of how
large they are. Both \(E,E'\) of Section 4 are bounded by (5).
Subdivide \([A,2A)\) into \(M=\lceil n^\rho\rceil\) equal
intervals, and do likewise for \(B\). First freeze the product
and Vaughan cuts on each individual side, leaving the ratio
test exact. On each cell use its right endpoint \(a_*\)
in \(l\le n/a\) and in \(d_a\). This is a global substitution
on that side, not yet a sum of separate errors over all pairs
of cells.

Indeed the changed product boundary costs at most
\(O(X/M+1)\) positions per label in a relevant dyad: either
there is no change, or \(n/a\asymp X\). Put
\(Y_A=(U\lfloor n^{111/256}\rfloor/A)^{1/2}\).
The shift in \(d_a\asymp Y_A\) is \(O(Y_A/M+1)\), where
\(Y_A\gg n^{0.08}\). In a changed triple \(ijh=l\)
either \(i\) or \(j\) must be in this short interval.
For each possible such factor \(i\) the remaining choices
number \(\lesssim X/i\), and similarly for \(j\). Thus
the total number of affected terms per label, including
the product boundary and its possible multiplicities,
is \(\lesssim X/M\). By divisor bounds and Parseval the
squared norm of the error over the circle is \(\lesssim n/M\),
uniformly with arbitrary label restrictions. The squared
norm of an unchanged or frozen side is \(\lesssim n\).
Hence the total error with the exact ratio cut is
\(\lesssim n/\sqrt M\) by Cauchy and the comparison device.

Intersect the cells with each individual interval.
The ratio test is a band between lines \(b=c a\) with
positive slope, omitting either boundary if appropriate.
Only \(O(M)\) pairs of cells can be undecided, and each
cell on either side meets only \(O(1)\) undecided partners:
every relevant slope is comparable to \(B/A\). This
includes arbitrary endpoint conventions. For any fixed
label with frozen long coefficients \(|z_l|\lesssim1\),
\[
  \sum_{r\bmod s}^{*}\int_{I_s}
    \left|\sum_{l\asymp X} z_l e(al(r/s+\beta))\right|^2d\beta
         \lesssim {(a,s) X\over a}\ll {(a,s)n\over a^2}.   \tag{19}
\]
In fact extend to all residues, change variable to \(a\beta\),
and use Parseval. The distinct centers have multiplicity
\((a,s)\) and disjoint intervals since \(2aK<n\).
The harmless fixed factor in the last inequality comes
from \(a<2A\).

For each cell, Cauchy over its at most \(O(A/M)\) labels
bounds its squared norm on the low arcs by \(O(A/M)\)
times the sum of (19) over these labels and low \(s\),
up to \(n^{o(1)}\). This holds for every further subset
of that cell. Since
\(\sum_{a\asymp A}(a,s)\ll A\tau(s)\), these upper bounds
sum over the cells to \(\lesssim n^{1+\varepsilon}/M\).
For each undecided pair insert the ratio cut by the comparison
device, using the same cell bounds. Sum by bounded overlap
and Cauchy over those pairs. Their total contribution is
\(\lesssim n^{1+\varepsilon}/M\), again saving a power.

At most \(M^2\) accepted pairs remain. On each of them
both waves are rectangular as in (6), now with
\(u_a=\alpha(a){\bf1}_{a\in I}\) for an interval \(I\),
and similarly for \(b\). We will have a saving per pair
more than sufficient for this cost.

## 7. Low reduced denominator, large analytic conductor

Work on one accepted pair. As in (15) discard blocks on
either side with \((m,n)>n^{1/1000}\); the cost is
\(\lesssim n^{1-1/2000}\) by (13) and Cauchy. For every
remaining block
\[
       m\le q n^{1/1000}\le n^{1/500},\qquad
       n^{0.09}\ll f(1+|t|)\ll n^{\kappa+1/1000}
                                 \quad(t\in\mathcal T_s).        \tag{20}
\]
Indeed if \(s>n^{1/5}\) use \(f=s/m\); otherwise the
exclusion in Section 4 forces \(|t|>n^{1/10}\).
The upper bound follows from \(fT\ll K/m\).

We prove \(U_\infty\lesssim n^{-0.003}\). In (8) write
\(a=gz\), expand \(\alpha(gz)\) over \(d\le U\), and remove
\((z,m/g)=1\) by inclusion-exclusion over \(e_0\mid m/g\).
Then \(z=Dw\) with \(D=[d/(d,g),e_0]\) and
\[
       Y={A\over gD}\gg n^{3/16-1/500},\qquad
       \sum_{d\le U,\ e_0\mid m/g}{1\over D}
               \le \tau(m)\tau(g)(1+\log U).
                                                                    \tag{21}
\]
Here \(gD\le md\); for the second estimate use
\(1/D\le(d,g)/d\) and sum over common divisors.
After extracting constant factors of modulus at most one
it suffices, on any interval \(J\subset[Y,2Y]\), to show
\[
           \left|\sum_{w\in J}\chi(w)w^{it}\right|
                                   \lesssim Y n^{-0.003}.         \tag{22}
\]

For clarity, smooth the endpoints in \(w/Y\) at width
\(\Delta=n^{-0.005}\) by convolution with a smooth compact
unit-mass kernel of that scale. The error is \(O(Y\Delta+1)\).
The resulting \(\psi_0\) is supported in \([1/2,3]\);
its Mellin transform on \(1/2\le\Re z\le2\) is
\(O((1+|\Im z|)^{-1})\) by bounded variation, and is
\(O_J(\Delta^{-J}(1+|\Im z|)^{-J})\) for every positive
integer \(J\), by differentiation. In the Mellin inversion
integral with factor \(Y^z L(z-it,\chi)\), shift to
\(\Re z=1/2\). The horizontal segments disappear by
these estimates and polynomial growth in fixed strips.
The only possible pole is for \(f=1\), giving
\(O(Y/(1+|t|))\), harmless by (20). The transform tail
\(|\Im z|>n^{0.01}\) on the new line is negligible by
taking sufficiently many derivatives. On the rest,
Petrow–Young, Theorem 1.1, gives
\[
      |L(1/2+iu-it,\chi)|
               \lesssim \big(f(1+|u-t|)\big)^{1/6}
               \lesssim n^{(\kappa+0.011)/6}.
\]
This includes the classical zeta Weyl estimate at conductor
one. Thus the shifted integral is
\(\lesssim Y^{1/2}n^{(\kappa+0.011)/6}\); the transform has
only logarithmic \(L^1\) cost in this range. By (21) this
proves (22) with room. Multiplying by \(g/A\), and using
\((g/A)Y=1/D\) and (21), proves the claimed short bound.

Use (13) with \(j=\infty\) on the remaining blocks and the
norm-one pairing. Even the larger pruning error above
saves \(1/2000\) in the exponent, and \(M^2\lesssim n^{2\rho}\).
The low contribution therefore saves a fixed power after
the grid errors of Section 6. Together with Sections 2 and
5, and summing the dyads and \(k_0\mid n\), this proves (3).

## 8. References and scope

- I. Petrow and M. P. Young, *The fourth moment of Dirichlet
  L-functions along a coset and the Weyl bound*, arXiv:1908.10346v3,
  Theorem 1.1. The primitive bound there has no cube-free
  restriction.
- For earlier enlarged-arc methods in Waring–Goldbach problems,
  see J. Liu, *Enlarged Major Arcs in Additive Problems*,
  Math. Notes 88 (2010), 395–401, and Part II, Proc. Steklov
  Inst. Math. 276 (2012), 176–192. The comparison here concerns
  the particular two signed linear-product waves in (2).
- B22 research notes 51, Sections 1–4, and 61, Sections 1,
  3–5: the original deep mask, comparison lemma, primitive
  blocks and conductor pairing. The earlier marked-row
  estimate, actual-amplitude clipping and sparse prime
  large sieve are not used as inputs to this proof.

This paper argument is not a Lean verification, a proof of
the remaining B22 estimate, or a result about the number
of ordinary Goldbach exceptions.

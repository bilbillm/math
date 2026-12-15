# A pointwise bridge from the B22 deep arcs to lattice discrepancy

**Candidate 51.** 15 December 2026 UTC. AI-assisted research draft.
We retain the actual long primes in the reference term. This makes
it possible to identify the deep-arc coefficient up to a power
error **for each target**, without a zero hypothesis. No estimate
of the same strength for the discrepancy itself is asserted.

## 1. Statement

Let \(n\) tend to infinity through positive integers,
\(L=1+\log n,\ U=\lfloor n^{1/16}\rfloor,\ Q=\lfloor n^{1/3}\rfloor\),
\(H=256Q\lfloor\log_2(n+2)\rfloor^2\), and \(\sigma=\pm1\).
Write \(e(t)=\exp(2\pi i t)\). On the circle let \(W_n\) be
the union of the arcs about reduced \(r/s\bmod1,\ 1\le s\le Q\),
of radii \(H/(sn)\). They are disjoint for large \(n\), and
the two ends of the unit interval at denominator one count as
a single arc. Define
\[
          J_n(m)=\int_{\mathbb T\setminus W_n}e(m\theta)\,d\theta .
\]
Take primes \(p,l>U\) and integer labels
\(n^{1/4}<a,b\le Q\), with \(x=ap,\ y=bl\) in \([1,4n]\).
In addition take arbitrary intervals in each coordinate
\[
                      a,\quad b,\quad b/a,\quad ab,\quad x,\quad y.
                                                                    \tag{1}
\]
Either convention at each endpoint is allowed. These tests,
including the basic ranges, are denoted by \(\mathcal B\).
They apply also to real \(a,b\) unless stated otherwise.

For \(D_1,D_2\le n^{1/10}\) take arbitrary complex coefficients
of modulus at most one and form
\[
   A(a)=\sum_{d\mid a,\ d\le D_1}u_d,\qquad
   B(b)=\sum_{f\mid b,\ f\le D_2}v_f,\qquad
   z_p,\ z'_l.
\]
All data may be chosen anew for each \(n\). The weights on a
divisor and a prime on the same side are **separable**. Set
\[
 \begin{split}
  P&=\sum_{\mathcal B}A(a)B(b)z_p z'_l\,{\bf1}_{x+\sigma y=n},\\
  D&=\sum_{\mathcal B}A(a)B(b)z_p z'_l\,J_n(x+\sigma y-n).
 \end{split}
\]
For each \(p,l\) let \(I_{p,l}\) be the set of real \(x\) passing
\(\mathcal B\) with \(y=\sigma(n-x),\ a=x/p,\ b=y/l\).
Use its total Lebesgue length even if it is disconnected. Put
\[
       V=\sum_{\substack{d\le D_1,\ f\le D_2\\p,l>U\ {\rm prime}}}
        u_dv_fz_p z'_l\,{(dp,fl){\bf1}_{(dp,fl)\mid n}\over dpfl}
                                                |I_{p,l}| .        \tag{2}
\]
Here and throughout, parentheses between integers denote gcd.
This is length divided by the actual lattice spacing, or zero
if the congruences are incompatible. Thus \(P-V\) is the sum
over those same four outer indices of the weighted errors in
counting the integers of \(I_{p,l}\) with
\(dp\mid x,\ fl\mid n-x\).

Write \(X\lesssim Y\) when \(X\ll_\epsilon n^\epsilon Y\)
for every fixed \(\epsilon>0\). Arbitrary factors \(n^{o(1)}\)
in the coefficient bounds are harmless by scaling. Put
\(E_j=1+D_j n^{-1/16}\).

**Theorem 1.** Uniformly as above,
\[
                     |D-(P-V)|\lesssim n^{239/240} E_1 E_2.     \tag{3}
\]
We can equivalently replace \(V\) here by the separated expression
\[
 \begin{split}
  V_0&=\mathcal R(n)\,\mathcal G(n),\\
  \mathcal R(n)&=\sum_{d\le D_1,\ f\le D_2}
               {u_d v_f\over df}(d,f){\bf1}_{(d,f)\mid n},\\
  \mathcal G(n)&=\sum_{p,l>U\ {\rm prime}}
                       {z_p z'_l\over pl}|I_{p,l}|.
 \end{split}                                                       \tag{4}
\]
No Riemann hypothesis, Siegel–Walfisz theorem, marked-row input
or estimate on prime distribution is used in Theorem 1.

**Corollary 2 (the original two deep weights).** Take
\(\sigma=1,\ x,y\le n,\ u_d=v_d=-\mu(d),\ D_1=D_2=U\),
\(z_p=\log p,\ z'_l=\log l\). Keep any interval constraints
on \(a,b\) and \(\log(b/a)\), with no other cuts in (1).
Let \(D^\Lambda,D^V\) denote the two sums of Note 31, (2),
with these label restrictions. Here the long variables
\(k,j>U\) are integers, \(ak,bj\le n\), with weights
\(\Lambda(k),\Lambda(j)\) or
\[
     V_a(k)=(\mu_{>h_a}*\Lambda_{>h_a}*{\bf1})(k),
       \qquad h_a=\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\rfloor,
\]
and similarly for \(b,j\), using Dirichlet convolution. This
notation for the Vaughan weight is separate from the volume (2).
Then
\[
 \begin{split}
     |D^\Lambda-(P-V)|&\lesssim n^{239/240},\\
     |D^V-(P-V)|&\lesssim n^{255/256}.                           \tag{5}
 \end{split}
\]
Both estimates hold in particular on the union
\(|\log(b/a)|>(1+\log n)^{3/50}\) and on its closed complement.
On the full separated gate the required estimate \(D^V=o(n)\)
on every sufficiently large even target is therefore equivalent
to \(P-V=o(n)\) there, with the quantitative comparison (5).
The latter estimate remains open. The power errors here are
weaker in size than some comparisons with additional analytic
input, but require no hypothesis on zeros. The exponent
\(239/240<255/256\) makes the mixed step the larger error
in the second line of (5).

The distinction from nearby results matters. Note 04, Sections
2–7, eliminated the wide arcs to arbitrary logarithmic precision
for the original weights; we use its approach but keep the
resonance instead of bounding it. Note 38 obtained a different
power comparison via a Dirichlet critical-line input. Note 45,
(1)–(2), controls \(P-V\) on average for more general arrays
fixed across the targets. Its power estimate is **not** a
pointwise bound. Our bridge permits coefficients chosen after
seeing the target but requires the stated separation and primes.

## 2. Reductions and a comparison lemma

We may restrict both primes to \(>\sqrt n\). On either side the
removed positions have product \(\le n^{5/6}\). The coefficient
at any product is \(n^{o(1)}\) by divisor bounds. The full-circle
and wide-arc costs are \(\lesssim n^{11/12}\), by Parseval and
Cauchy, allowing an additional logarithmic cost to impose the
two-label gates as explained below. On the continuous side a
small prime restricts the corresponding \(x\) or \(y\) to length
\(\le n^{5/6}\). The sum of absolute density factors in (2)
without lengths is \(n^{o(1)}\): group by \(h=dp,\ k=fl\)
with divisor-bounded multiplicity and use
\(\sum_{h,k\le n^2}(h,k)/(hk)\ll L^3\), by extracting a common
divisor. Only primes \(\le4n\) are relevant. The analogous
bound for (4) is immediate.

For distinct retained primes \((dp,fl)=(d,f)\). For equal
retained primes the change from (2) to (4) costs
\[
 \lesssim n\left(\sum_{p>\sqrt n}p^{-2}
         +\sum_{\substack{p\mid n\\p>\sqrt n}}p^{-1}\right)
              \lesssim n^{1/2},
\]
since the old density is nonzero only for \(p\mid n\). Hence we
work with (4) and the retained primes only.

Here is the comparison lemma of Note 04 in the form we use.
A bound for the sum of a finite tensor over **every** Cartesian
subrectangle remains true with an \(O(\log n)\) factor after
multiplication by \({\bf1}_{f(i)<g(j)}\) for integer functions
of two individual coordinates with values in \([0,4n+1]\).
At each of \(O(\log n)\) binary digits record the two different
bits in the indicated order and require equality of the preceding
prefixes. Enforce equality by averaging products of independent
fair signs indexed by the prefix, using the same list on both
sides. Each signed sum is a combination of four rectangles.
This works within every initial subrectangle, so it iterates.
Every product or ratio cut here is a bounded number of such
comparisons: use floors for strict lower tests, ceilings minus
one for inclusive lower tests, complements for upper tests,
and clip or translate indices as necessary. The labels are
positive. In the preceding Parseval step the \(x,y\) limitations
can already be imposed on the individual sides.

By orthogonality \(P-D\) is the integral over \(W_n\) with the
phase \(e(-n\theta)\). Separate denominators \(s\) according to
\[
           r_0=s/(s,n),\qquad
  r_0\ge n^{1/60}\ \text{(high)},\quad
  r_0<n^{1/60}\ \text{(low)}.
\]
We first prove a high bound \(\lesssim n^{239/240}\) even for
arbitrary coefficients \(A(a),B(b)\) of size \(n^{o(1)}\).
For this part use the comparison lemma above to remove (1)
except individual ranges. Split into dyadic boxes for the two
labels and both primes. Require only boxes meeting the product
limits. On one side write \(a\asymp A_0,\ p\asymp X\) with
lower dyadic endpoints \(A_0,X\), and \(N_0=A_0 X\le4n\).
The other side has independent parameters. We may absorb
arbitrary further individual subsets in the coefficients.
The wave on the first side is
\[
        S(\theta)=\sum_a A(a)\sum_p z_p e(ap\theta).
\]
We extend coefficients by zero off the box. The second wave
uses the phase with sign \(\sigma\); complex conjugating a wave
with conjugated coefficients treats the minus case in all
norms below.

## 3. High denominators: the wave estimates

Group \(s\) in a dyad \([D_0,2D_0)\). Take a fixed small
\(\omega>0\), \(T'=10^4(1+H/D_0)n^\omega\). Factors
\(n^{O(\omega)}\) below have absolute exponents and can be
absorbed at the end by taking \(\omega\) arbitrarily small.
Two elementary bounds used in Note 04 are recorded here.

For coefficients with \(\sum|w_m|\le n^5\) supported on
\(N_0\le m\le4N_0\),
\[
 \int_{|\beta|\le H/(sn)}\left|\sum_m w_m e(m\beta)\right|^2d\beta
 \ll {1\over N_0}\int_{|t|\le T'}
         \left|\sum_m w_m(m/N_0)^{it}\right|^2dt+O(n^{-100}).
                                                                    \tag{6}
\]
Indeed use Fourier inversion in \(u=\log(m/N_0)\) with a smooth
bump equal to one on \([0,\log4]\), supported on \([-1,2]\).
For \(\lambda=N_0\beta\) the transform of the bump times
\(e(\lambda e^u)\) decays as \(O_j(|t|^{-j})\) for
\(|t|>T'\) by nonstationary integration by parts. Choose \(j\)
sufficiently large in terms of \(\omega\). For the truncated
part extend the squared integral in \(\lambda\) to the line,
use Plancherel after the change of variables \(e^u\), then
Plancherel in \(u\). The Jacobian is bounded on the support.

For \(g\ge1\) put
\(V_d(r,t)=\sum_p z_p (p/X)^{it} e(rp/d)\) and
\[
 \sum_{d\asymp D_0/g}\sum_{r\bmod d}^{*}
                 \int_{|t|\le T'}|V_d(r,t)|^2dt
             \lesssim (X+T'(D_0/g)^2)X .                         \tag{7}
\]
Here \(D_0/g\le d<2D_0/g\), and an empty range gives zero.
For a proof, frequencies \(r/d\) are separated by
\(\gg(g/D_0)^2\). With \(h=1/T'\), Plancherel bounds each
integral by \(O(h^{-2})\) times the integral over \(w\) of
the square modulus of the sum restricted to
\(w<\log(p/X)\le w+h\). This follows from the lower bound
\(\gg h\) for the modulus of the Fourier transform of the
interval of length \(h\) on this frequency range. At fixed
\(w\) apply the additive large sieve on an interval of length
\(O(1+hX)\). Each term occurs over length \(h\) in \(w\).
As \(D_0/g>1/2\) in nonempty ranges this proves (7). The
additive large sieve here follows by averaging the squared
polynomial on disjoint arcs at the separation scale and bounding
the integrated absolute derivative by Cauchy and Parseval after
removing the lowest frequency.

Split \(a\) according to \(g=(a,s)\), put \(d=s/g\),
\(Z=A_0/g\ge1/2\) for occupied groups, and write \(a=gb\)
locally. For a character \(\chi\) of the units modulo \(d\) put
\[
 F_\chi(t)=\sum_{gb\ \text{in the box},\ (b,d)=1}
                      A(gb)\chi(b)(gb/A_0)^{it}.
\]
Use normalized counting measure on the units. At \(r/s+\beta\)
the \(g\)-part of the wave is a function of \(r\bmod d\).
Its ordinary multiplicative Fourier coefficients are denoted
\(C_\chi(\beta)\). In (6), its multiplicative Fourier coefficient
after passing to the Mellin polynomial is
\(F_\chi(t)\widehat V_d(\chi,t)\), by the change \(r\mapsto rb\).
The operation is linear and independent of \(\beta,t\).
We also view these characters as characters modulo \(s\) by
pullback; reduction on the unit groups is surjective. All
statements include the trivial group at modulus one.

Use unnormalized counting norms on the **coefficient vectors**.
Define
\[
 \begin{split}
  M_\chi &=\sup_{|t|\le T'}|F_\chi(t)|,\qquad
       H_g=1+{n^{1/3}g\over A_0^2},\\
  B_{s,g}&={Z\over\sqrt{N_0}}
     \left(\sum_{\chi\bmod d}\int_{|t|\le T'}
                         |\widehat V_d(\chi,t)|^2\,dt\right)^{1/2}.
 \end{split}
\]
All the errors \(O(n^{-100})\) in (6), even after taking roots
and summing, are negligible. Omitting these errors, we have
\[
 \begin{split}
  \left\|\|C(\beta)\|_2\right\|_{L^2_\beta}
         &\lesssim B_{s,g},\\
  \left\|\|C(\beta)\|_{4/3}\right\|_{L^2_\beta}
         &\lesssim n^{\omega/4}H_g^{1/4} B_{s,g},                \tag{8}\\
  \sum_{\substack{s\asymp D_0\\g\mid s}}
               \varphi(s) B_{s,g}^2 &\lesssim n^{1+\omega}/g
                         \quad\text{for each fixed }g .
 \end{split}
\]
The \(\beta\)-range is that of the arc. For the first inequality
use \(M_\chi\lesssim Z\). For the second use Minkowski to put
\(L^2_\beta\) inside the coefficient norm; then apply (6) to
each coefficient and Hölder with exponents \(4,2\) for the
product in \(\ell^{4/3}\). The needed fourth moment is
\[
           \sum_{\chi\bmod d} M_\chi^4
             \lesssim Z^4+d(T'+1)Z^2
             \lesssim Z^4 n^\omega H_g.                         \tag{9}
\]
Indeed a unit-length Sobolev bound majorizes each supremum to
the fourth power by a constant times the integral of
\(|F_\chi|^4+|F'_\chi|^4\) over \(|t|\le T'+1\). The derivative
only adds bounded logarithms. Expand the square polynomial on
products of two \(b\)'s of size \(\asymp Z^2\) with coefficients
\(n^{o(1)}\). Character orthogonality costs at most \(d\) and
forces congruence modulo \(d\). The diagonal costs
\(\lesssim d(T'+1)Z^2\). For a difference \(jd\ne0\) the time
integral is \(O(Z^2/(|j|d))\); summing gives \(\lesssim Z^4\).
Finally \(d(T'+1)\lesssim n^{1/3+\omega}/g\).

For the last line of (8) use multiplicative Plancherel,
\(\varphi(s)/\varphi(d)\le g\), and (7). The result is at most
\[
      \lesssim {gZ^2\over N_0}
                  (X+T'(D_0/g)^2)X
       ={A_0\over g}(X+T'(D_0/g)^2)
       \lesssim n^{1+\omega}/g ,
\]
since \(A_0 X\le4n,\ A_0\le n^{1/3}\) and
\(T'D_0^2\lesssim n^{2/3+\omega}\). This argument does not
require \(X\) itself to exceed \(n^{2/3}\).

## 4. High denominators: a fourth-moment interpolation

For any two characters on the units modulo \(s\) form the matrix
\[
     \mathcal T_{\chi,\psi}={1\over\varphi(s)}
             \sum_{r\bmod s}^{*}\chi(r)\psi(r)e(-nr/s).
\]
It has \(\ell^2\)-operator norm one by Plancherel. Its entries
are \(\lesssim r_0^{-1/2}\). To see this, the additive phase
descends to modulus \(r_0=s/(s,n)\) with primitive numerator.
If the product character does not descend, the sum is zero by
averaging on the kernel. Otherwise the average is a normalized
Gauss sum modulo \(r_0\); the unnormalized sum is bounded by
\(\sqrt{r_0}\) by additive Parseval since all unit frequencies
have equal magnitude. Interpolating the \(\ell^1\)-to-\(\ell^\infty\)
and \(\ell^2\)-to-\(\ell^2\) bounds gives
\[
        \|\mathcal T\|_{\ell^{4/3}\to\ell^4}
                       \lesssim r_0^{-1/4}.                     \tag{10}
\]
The same bounds hold for any submatrix from pulled-back
characters, and also if one family is conjugated.

First discard components with \((g,n)>n^{1/60}\) on either
side using the \(\ell^2\) bound. Indeed the sum of \(1/g\)
over these \(g\le Q\) is
\(\ll L\sum_{k\mid n,\ k>n^{1/60}}1/k\lesssim n^{-1/60}\).
Thus by (8), Cauchy in \(\beta,s\) and over divisors of each
\(s\), such pairs cost \(\lesssim n^{1+\omega-1/120}\).
There are at most \(n^{o(1)}\) divisors for each \(s\).

For all other components \(g\le n^{1/60}r_0\), and
\[
 H_g\ll 1+\min(g n^{-1/6}, n^{1/12})
       \le 1+\min(r_0 n^{-3/20},n^{1/12})
\]
up to absolute constants, since \(A_0\gg n^{1/4}\) and \(g\le
2A_0\). For the independent second side the same holds for
\(H'_{g'}\). When \(r_0\ge n^{1/60}\),
\[
               H_g H'_{g'}/r_0\ll n^{-1/60}.                   \tag{11}
\]
For example, the square of the minimum divided by \(r_0\)
is at most \(n^{-3/20+1/12}=n^{-1/15}\) by taking one
copy of each bound. For each \(s,g,g'\), apply (10) to the
two **actual \(\beta\)-waves**, use Cauchy in \(\beta\) and
(8), and restore the factor \(\varphi(s)\). By (11) this costs
\[
       \lesssim n^{-1/240+\omega/2}\varphi(s)B_{s,g}B'_{s,g'} .
\]
The extra factor \(e(-n\beta)\) has modulus one. Cauchy on
the divisor lists and the last line of (8) sum this bound to
\(\lesssim n^{1-1/240+3\omega/2}\) over the dyad. Letting
\(\omega\) be arbitrarily small proves the high estimate.
This replaces the large-character cutoff of Note 04 by one
interpolation, without taking the two Mellin frequencies equal.

## 5. Low denominators: geometric subdivisions

Let \(\mathcal D\) be the low denominators. Then
\[
    \#\mathcal D\le\tau(n)n^{1/60},\qquad
    \nu(\mathbb T)\le 2H(\#\mathcal D)/n,                       \tag{12}
\]
where \(\nu\) is Lebesgue measure on these arcs. The first
bound records \((s,n)\) and \(r_0\). Split the labels into
dyads \([A_0,2A_0)\) and \([B_0,2B_0)\); we use all retained
primes, not a prime dyad, in this part. Let
\[
     P_a(\theta)=\sum_{\substack{p>\sqrt n\ {\rm prime}\\
                                   ap\ \text{in its range}}}
                                 z_p e(ap\theta).
\]
The product range is an interval including the prescribed
limitations in (1).

In a dyad pair subdivide both axes in halves simultaneously.
Accept squares where the two joint tests in (1) hold throughout,
discard those where they fail throughout, and subdivide the
remaining squares. Here squares are rectangles with equal
*relative* subdivisions of the two dyads. Clip all cells by
the separate label intervals. Stop at
\(M=2^{\lfloor\log_2(n)/48\rfloor}\) subdivisions on each axis.
Use disjoint half-open cells and test on real points. In a row
at level \(m=2^j\) only \(O(1)\) cells can meet any boundary,
and similarly for columns. Indeed the boundaries are at most
four graphs \(b=ca\) or \(b=c/a\) with positive constants;
inside the dyads their derivatives have magnitude comparable
to \(B_0/A_0\), with the inverse assertion too. The separate
label ranges can simply be intersected after this subdivision.
Hence at most \(O(M)\) rectangles in all are accepted and
at most \(O(M)\) are left undecided, the latter with bounded
projection multiplicity on each axis.

The undecided cells cost \(\lesssim n^{239/240}\) in the low
integral. For a single \(a\) and \(s\in\mathcal D\),
\[
   \sum_{r\bmod s}^*\int_{|\beta|\le H/(sn)}
               |P_a(r/s+\beta)|^2d\beta
             \lesssim {n(a,s)\over a^2}.                        \tag{13}
\]
Extend to all residues and substitute \(w=a\beta\). The distinct
centers \(ar/s\bmod1\) are at least \(1/s\) apart with multiplicity
\((a,s)\); the intervals are disjoint at distinct centers since
\(2aH<n\) eventually. Parseval gives (13), including the
Jacobian \(1/a\). For any independent restrictions of the two
label axes, Cauchy on each short interval in \(a\), (13) and
\(\sum_{a\le2A_0}(a,s)\le2A_0\tau(s)\) give total squared
energy of its waves over the undecided cells
\[
                 \lesssim n(\#\mathcal D)/M
                              \lesssim n^{239/240}.
\]
Here each interval contains \(O(A_0/M)\) integers and the
overlap is bounded. The second side obeys the same bound.
Use Cauchy on the paired integral. This bounds the tensor
already masked by the union of undecided cells over arbitrary
axis restrictions. The comparison lemma now enforces the
remaining exact gates inside that union at logarithmic cost.

## 6. Extracting the low resonance

On one accepted rectangle with first interval \(I\), put
\[
 F_I(\theta)=\sum_{a\in I} A(a)P_a(\theta),\qquad
 T_I(\beta)=\sum_{a\in I}P_a(\beta),\qquad
 \eta_s=\sum_{d\le D_1,\ s\mid d}u_d/d ,
\]
with integer labels understood. For reduced \(r/s\) and
\(|\beta|\le H/(sn)\),
\[
   F_I(r/s+\beta)=\eta_s T_I(\beta)+
                   O\big(n^{13/16+o(1)} E_1\big),\qquad
                   |\eta_s|\lesssim 1/s.                       \tag{14}
\]
The same holds on the other side with symbols \(F'_{I'},T'_{I'}\)
and \(\eta'_s\), at the signed frequency \(\sigma(r/s+\beta)\).

We recall the discrete spacing argument from Note 04 to justify
uniformity. Put \(X_0=4n/A_0\ge s\). For \(1\le p\le X_0\)
and \(0\le h<d\), consider
\[
                z(p,h)=rp/s+h/d+\beta p .
\]
Among pairs with **nonintegral rational part**, at most
\(12(d,s)d X_0\Delta\) have \(\|z(p,h)\|\le\Delta\) for
\(\Delta\ge1/A_0\). Indeed write
\(j=drp+sh-ksd\ne0\) for a nearest integer \(k\).
There are at most \(2sd(\Delta+|\beta|X_0)\) possible nonzero
\(j\)'s. At fixed \(j\), \(p\) occupies at most one class
modulo \(s_0=s/(d,s)\), and \(h\) is unique at fixed \(p\)
by subtraction modulo \(sd\). Thus there are at most
\(1+X_0/s_0\) choices, and when \(\beta\ne0\) also at most
\(1+2\Delta/(s_0|\beta|)\). Use the former if
\(|\beta|X_0\le\Delta\), the latter otherwise, noting that
\(s_0|\beta|\le1/A_0\). This proves the stated bound.

For fixed \(p\), the permitted \(a\)'s form an interval before
expanding \(A(a)\). Use
\({\bf1}_{d\mid a}=d^{-1}\sum_{0\le h<d}e(ah/d)\).
The geometric-sum bound \(\ll\min(A_0,\|z\|^{-1})\) and dyadic
rings from \(1/A_0\) imply total error
\(\lesssim X_0\sum_{d\le D_1}(d,s)\lesssim X_0 D_1\),
using the spacing argument. The rational phase is integral for
a unique \(h\) exactly when \(s\mid d\), since the actual primes
satisfy \((p,s)=1\). These terms give exactly the main term
of (14).

For summing the cross errors we also need
\[
 |T_I(\beta)|\lesssim
        \min(n,\,X_0+|\beta|^{-1}),\qquad
 \int_{|\beta|\le H/(sn)} |T_I(\beta)|d\beta
          \lesssim 1+X_0 H/(sn)\lesssim n^{1/12}.               \tag{15}
\]
Interpret the pointwise bound at zero by the trivial estimate.
For the nontrivial bound sum
\(\min(A_0,\|p\beta\|^{-1})\) over all positive integers
\(p\le X_0\). Those with nearest integer zero cost
\(O(L/|\beta|)\). For each nonzero nearest integer the cost is
\(O(A_0+L/|\beta|)\) by spacing; there are \(O(X_0|\beta|)\)
such integers and \(A_0|\beta|\le1\). Integrating gives (15).

For all accepted rectangles together the error-error term is
bounded by (12) and (14) by
\[
   \lesssim M\,n^{1/3-1+1/60}\,n^{13/8} E_1E_2
                         \lesssim n^{239/240} E_1E_2 .          \tag{16}
\]
For the cross terms use (15), (14), and \(s|\eta_s|\lesssim1\),
likewise for \(\eta'_s\). The bound is
\[
        \lesssim M\,n^{1/60+13/16+1/12}(E_1+E_2)
                            \lesssim n^{14/15}E_1E_2 .
\]
Thus one need only evaluate the product of the two resonances.

## 7. Separating the arithmetic and real factors

With \(c_s(n)=\sum_{r\bmod s}^{*} e(nr/s)\), the remaining
expression for one rectangle is
\[
 \sum_{s\in\mathcal D}c_s(n)\eta_s\eta'_s
   \int_{|\beta|\le H/(sn)}
                T_I(\beta)T'_{I'}(\sigma\beta)e(-n\beta)\,d\beta.
                                                                    \tag{17}
\]
The scalar sum of absolute coefficients is \(\lesssim1\), and
its tail over \(s>Y\) is \(\lesssim Y^{-1}\), for any \(Y\ge1\):
use \(|c_s(n)|\le\sum_{j\mid s,\ j\mid n} j\), (14), and
sum first over multiples of \(j\).

There is a minor bookkeeping point in using that tail: one
must not multiply a mere \(n^{-1/60}\) saving by \(M\).
Instead truncate at \(s\le n^{1/16}\) within \(\mathcal D\).
Each integral is \(\lesssim n\) by full-period Parseval and
divisor bounds, so all the discarded terms cost
\(\lesssim Mn^{1-1/16}\) over the rectangles. For the retained
\(s\) the arc reaches at least \(b=n^{-1+1/16}\) on each side.
Replace the integral by the range \([-b,b]\): by (15) the cost
per rectangle, after absolute summation, is
\[
            \lesssim n^{3/2}H/n+1/b
                             \lesssim n^{15/16}.
\]
The central integration is now independent of \(s\).

For the central piece replace the integer-label sum at each
\(p\) by its integral over real labels,
\[
      \widetilde T_I(\beta)=\sum_{p>\sqrt n}
          {z_p\over p}\int_{pI\ \cap\ \text{product range}}
                                             e(x\beta)\,dx .
\]
Only primes occurring for real or integer labels are needed.
By endpoint rounding and total variation the error for a fixed
\(p\) before its weight is \(O(1+n|\beta|)\). Thus the total
pointwise error on \([-b,b]\) is \(\lesssim n^{3/4+1/16}\).
Both complete waves have size \(\lesssim n\). The cost in the
central integral is consequently \(\lesssim n^{3/4+2/16}\)
per rectangle. The continuous waves obey
\(|\widetilde T_I|\lesssim\min(n,|\beta|^{-1})\) by direct
integration and the harmonic sum, so extending the central
integral to the real line costs \(\lesssim1/b\). These bounds,
even after multiplication by \(M\), are sufficient for (3).

By Fourier inversion on each interval pair the full real-line
integral equals
\[
         \sum_{p,l>\sqrt n}{z_p z'_l\over pl}
               \left|\{x:x\in pI,\ \sigma(n-x)\in lI',
                       \ x,y\ \text{in their product ranges}\}\right|.
\]
Indeed the convolution of the two interval indicators (one
reflected for the negative sign) is continuous and the product
of their transforms is integrable. Summing over accepted
rectangles gives the corresponding part of \(\mathcal G(n)\).
In particular this sum has size \(\lesssim n\) by disjointness,
not \(Mn\).

It remains to restore the continuous part inside the undecided
cells. A nonempty piece for fixed \(p,l\) requires
\(pA_0,lB_0\le4n\). Within any such cell meeting a joint
boundary, some fixed boundary constant \(c>0\) satisfies
\[
       |b-ca|\ll B_0/M\quad\text{or}\quad
       |ab-c|\ll A_0B_0/M .
\]
On the line \(x+\sigma y=n\), the product test therefore
restricts the quadratic \(x\sigma(n-x)\) to an interval of
length \(O(n^2/M)\), giving total \(x\)-length \(O(n/\sqrt M)\)
even at a stationary point. For the ratio test,
\(|y-(cl/p)x|\ll n/M\). In the plus case the slope has
absolute value at least one. In the minus case a nonempty
strip implies \(|1-cl/p|\ge1/8\) for large \(n\), since
\(|(1-cl/p)x-n|\ll n/M\) and \(x\le4n\). Each ratio strip
therefore has length \(O(n/M)\). There are only four possible
boundaries, so the loss in \(\mathcal G(n)\) is
\(\lesssim n/\sqrt M\) by harmonic summation. All dyad pairs
cost only logarithmic factors.

Now extend the scalar sum in (17), common to **all** real
volumes, to all \(s\ge1\). The missing \(s\)'s satisfy
\(s\ge n^{1/60}\), including the high denominators. Hence the
cost against the combined volume is \(\lesssim n^{1-1/60}\).
Finally
\[
   \sum_{s\ge1}c_s(n)\eta_s\eta'_s
       =\sum_{d\le D_1,\ f\le D_2}{u_dv_f\over df}
                         \sum_{s\mid(d,f)}c_s(n)=\mathcal R(n)
\]
by ordinary additive orthogonality. Thus \(P-D=V_0\) up to
the error (3). This proves Theorem 1.

## 8. The two original cuts

The logarithmic prime weights are allowed by scaling. In
passing to \(\Lambda\), prime powers of exponent at least
two give at most \(n^{5/6+o(1)}\) product records on one
side, using at most \(n^{1/3}\) labels. Each product has
multiplicity \(n^{o(1)}\). Parseval, Cauchy and the comparison
lemma for the ratio gate give a cost \(\lesssim n^{11/12}\)
in the deep integral. This proves the first line of (5).
The second now follows from the previously established three
mixed estimates of Note 31, Section 5, before its final gate.
In the notation there these are the full-matrix estimates of
[MIX] for \(J_{\rm one},J_{\rm two},J_{\rm swap}\) at cost
\(n^{255/256+o(1)}\) with arbitrary bounded separated label
multipliers. Use the two single-label interval indicators in
those multipliers and apply binary comparison to each endpoint
of the ratio interval. This is exactly the slope step there,
not a mixed estimate for the additional product tests of
Theorem 1.

## Sources and scope

* [Official separated parent and subproblems](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933).
  The mixed problem and the remaining bilateral problem are
  distinct. The algebraic decomposition and recombination are
  due to the upstream project.
* Note 04, *Eliminating the whole wide-arc part of the separated
  prime chart*, SHA-256
  9d3186e6a65959ee31b9be38ebc4abf1ad66a71669d53a4481efe052da844eec.
  Sections 2–7 supply the cut lemma, hybrid estimate, high/low
  architecture and alias spacing used here. The high interpolation,
  subdivision budget and preservation of the resonance change
  the quantitative conclusion. Earlier Lean verification does
  not constitute a formalization of these changes.
* Note 31, *Moving ratio windows in the B22 correlation*,
  Section 5 and its original mixed source [MIX], respectively
  SHA-256
  304a5c42c29ff034d97fdab073018644aa9926de287bf5e9bb3ca175322da70a
  and
  7bb37e0a99ebda6a7580076ea16bdac48400b383f16208905738e298ec0acfb8.
* Note 38, *A power-scale comparison at the original B22 cutoffs*,
  SHA-256
  a15412af54d0b57bd601687b4dc2902735477b76aa47d1365973d53140613044.
  Its arithmetic expression via prime densities differs from
  (2). Its stronger analytic input is not needed for (3).
* Note 45, *A lattice prediction for moving B22 boxes without a zero
  hypothesis*, SHA-256
  0b0021424aa4ab232f8d80eb1d32c54df185508ae0625ce4a20711a08113c7c3.
  It gives the averaged lattice result for arrays. Finite
  Ramanujan expansions and additive sieve-function correlations
  have substantial precedent, including
  [Coppola, Murty and Saha](https://arxiv.org/pdf/1612.03136)
  and [Coppola and Murty](https://arxiv.org/pdf/1705.07193).
  No priority claim for these identities or methods is made.

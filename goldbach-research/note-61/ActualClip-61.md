# Clipping the actual short weights in the B22 deep integrals

**Research note 61.** 15 December 2026 UTC. AI-assisted paper
draft. In both separated integrals the two tests of Note 60
can be made on the actual short weights, not on a common
upper envelope for a small-prime profile. We prove a bound
on the removed arcs for arbitrary short coefficients in
terms of their absolute masses on divisibility classes.
The new post-marking tail bound does not need a
Dirichlet critical-line theorem. Preliminary marked deletion uses the upstream
Chowla estimates, which do use the primitive Dirichlet
critical-line theorem of Alpöge with Claude. No further
zero hypothesis is imposed. At a low reduced
denominator we use a sparse family of characters and times,
rather than uniform prime cancellation. The high-denominator
argument must keep track of which character conductors can
pair. In particular one cannot allow a divisor loss in
the target itself.

## 1. Results

For a large even integer \(n\), put
\[
 L=\log n,\quad U=\lfloor n^{1/16}\rfloor,\quad
 Q=\lfloor n^{1/3}\rfloor,\quad H=256Q\lfloor\log_2(n+2)\rfloor^2.
\]
Use labels \(n^{1/4}<a,b\le Q\) and
\(\alpha(a)=-\sum_{d\mid a,\ d\le U}\mu(d)\).
Here \(\mu\) is the Möbius function. Write \(e(x)=\exp(2\pi i x)\)
and let \(W\) be the union on the circle of the arcs of radii
\(H/(sn)\) at all reduced \(r/s\bmod 1,\ 1\le s\le Q\).
They are disjoint for large \(n\). At a pair of labels use
\[
\begin{split}
 P_{a,b}&=\sum_{\substack{ap+bl=n\\ p,l>U\ {\rm prime}}}
                                               \log p\log l,\\
 D^R_{a,b}&=\int_{\mathbb T\setminus W}
      F_a^R(\theta)F_b^R(\theta)e(-n\theta)d\theta,\qquad
 F_a^R(\theta)=\sum_{U<i\le n/a}R(a,i)e(ai\theta),\\
 R(a,i)&=\Lambda(i)\quad\text{or}\quad
 V(a,i)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(i),\qquad
 d_a=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\right\rfloor .
\end{split}                                                     \tag{1}
\]
The circle has mass one, \(*\) is Dirichlet convolution and
both truncations are strict. No offset is omitted. For
\(X=P,D^\Lambda,D^V\) write
\[
 X[E]=\sum_{\substack{a,b\ {\rm as\ above}\\
             |\log(b/a)|>(1+L)^{3/50}\\ E}}
                           \alpha(a)\alpha(b)X_{a,b}.
\]
Use \(X[{\rm all}]\) for the unfiltered sum.

Keep the original marking rule as in Note 60. Given
\(0<\varepsilon<1\) and a positive integer \(k\), a label
occupies band \(0\le j<\lfloor(1/2-\varepsilon/4)\log_2 L\rfloor\)
if it has a prime divisor \(p\nmid n\) with
\(2^j L^{\varepsilon/8}<\log p\le2^{j+1}L^{\varepsilon/8}\).
It is marked if it occupies \(2k\) bands separated pairwise
by at least three indices in absolute difference.
Let \(\mathcal U\) require **both** labels unmarked. Put
\[
 \begin{split}
 \lambda&=1/\log 2,\quad \delta=1-\lambda+\lambda\log\lambda,
      \quad d=(1-\delta)/2,\\
 \Psi(t)&=\tfrac12\left(\frac{\Gamma(1+t)}{\Gamma(1+t/2)^2}-t+1\right),
       \qquad x_t=\Psi'(t),\\
 G_j(t)&=j\Psi(t)+(2-j)d-j(t-1)x_t \qquad (j=1,2).
 \end{split}                                                    \tag{2}
\]
For \(t_j\) the unique zero of \(G_j\) above \(14/5\)
(Note 60, Section 2), take \(\gamma_j=jx_{t_j}\). Thus
\(\gamma_1\simeq0.57023508,\ \gamma_2\simeq0.68986794\).

**Theorem 1 (actual clipping).** For any fixed \(\eta>0\)
one can fix sufficiently small \(\varepsilon>0\), then a
fixed \(k\), so that for every sufficiently large even \(n\)
and all three \(X\),
\[
 \begin{split}
 \mathcal C_{\rm act}
    &=\mathcal U\ \cap\ \{
     |\alpha(a)|,|\alpha(b)|\le L^{\gamma_1+\eta},
              \quad |\alpha(a)\alpha(b)|\le L^{\gamma_2+\eta}\},\\
 X[{\rm all}]&=X[\mathcal C_{\rm act}]+O(nL^{-c})
 \end{split}                                                    \tag{3}
\]
for some \(c>0\). Either clipped deep sum agrees with the
clipped prime equation up to \(O(nL^{-c})\). We do not
claim arbitrary log savings for this last comparison.

Here is a stronger upper statement for the tail **after**
marking. A mask is a product of two arbitrary complex
one-label multipliers of moduli at most one, and at most
a fixed number of tests \(u(a)<v(b)\) or \(u(a)\le v(b)\)
with arbitrary real functions. All choices may depend on
\(n\). This includes a ratio interval, up to a bounded
number of such masks. Write \(X_M[E]\) when the extra
mask \(M\) is used in \(X[E]\).

**Theorem 2 (masked tails).** Put \(A_1=|\alpha(a)|\),
\(A_2=|\alpha(a)\alpha(b)|\). For \(t\ge14/5\) fixed,
\(j=1,2\), any fixed \(\xi>0\), all sufficiently small
fixed \(\varepsilon>0\) and any fixed \(k\),
\[
  \left|X_M[\mathcal U,\ A_j>L^{jx_t}]\right|
                        \ll n L^{G_j(t)+\xi}.                   \tag{4}
\]
If both labels are additionally restricted to specified
individual dyads, subtract 2 in the exponent on the right.
One may exchange the label roles. These estimates do not
control the sum of absolute values over **all** pairs
inside the deep integrals. The lower bounds on actual
prime pairs of each sign in Note 60 still apply to \(P\).
They do not establish sharpness for a signed deep sum or
for any cancellation argument. No endpoint at \(\eta=0\)
is asserted.

The point of (3) for a deep sum is that the order test for
the actual weights is not a small-prime profile. Note 60
gives an envelope sufficient for retaining small weights
and obtains a stronger comparison on the retained profiles.
It does not license the exact amplitude tests there. We
will bound the contribution of the deleted part directly.

## 2. A dyadic estimate and its application

Hereafter a dyad is half-open \([A,2A)\); on the short
sides always intersect it with the label range. Put
\[
  G=\exp((\log L)^3),\qquad
  m_A(u)=\max_{1\le g\le G}
        \frac{g}{\tau(g)^{b_0} A}\sum_{\substack{a\ {\rm in\ dyad}\\g\mid a}}
                                      |u(a)|,                   \tag{5}
\]
where \(\tau\) counts divisors and the fixed exponent \(b_0\ge1\)
can be chosen as large as needed. Use \(m_B\)
on the other side. We use \(L^{o(1)}\) for an arbitrarily
small fixed positive power loss; constants can depend on
fixed parameters. The letters \(C,C'\) may indicate different
positive constants at different occurrences.

**Theorem 3 (divisibility masses).** For \(u(a)=\alpha(a)u_0(a)\),
\(v(b)=\alpha(b)v_0(b)\), \(|u_0|,|v_0|\le1\), any fixed \(J>0\)
and dyad pair as above,
\[
 \left|\sum_{a,b}u(a)v(b) M(a,b) X_{a,b}\right|
       \ll n L^{o(1)}m_A(u)m_B(v)+O_J(nL^{-J}).                   \tag{6}
\]
No separation gate is needed in (6). For \(P,D^\Lambda\)
it suffices that \(|u(a)|\le\tau(a), |v(b)|\le\tau(b)\).
There is no unmarking requirement in this theorem.

First consider (6) **without** order tests; one-label
multipliers can be incorporated in \(u,v\) and only decrease
the masses. For \(P\) use the two-residue sieve of Note 55,
Section 2, giving
\(P_{a,b}\ll n L^{o(1)}(a,b,n)/(ab)\) as in Note 60, (15).
Here \((a,b,n)\) denotes the common gcd. Bound it by
\(\sum_{g\mid a,b,n}g\). For \(g\le G\) use (5), and for
larger \(g\) use
\[
  \sum_{a\ {\rm in\ dyad},\ g\mid a}\tau(a)\ll A L\tau(g)/g .
\]
For fixed \(C>0\),
\[
   \sum_{g\mid n}\frac{\tau(g)^C}{g}=L^{o(1)},\qquad
   \sum_{\substack{g\mid n\\g>G}}\frac{\tau(g)^C}{g}\ll_{C,J}L^{-J}.  \tag{7}
\]
Indeed insert \(g^{1/\log L}\) in the first sum: primes
through \(L^2\) still have bounded tilt, their reciprocal
sum is \(O(\log\log L)\), and larger prime divisors cost
\(O(1)\) by their number and size. Apply Rankin for the tail.

For the deep sums we will prove in Sections 3–6
\[
 \left|\int_W S_u(\theta)S_v(\theta)e(-n\theta)d\theta\right|
       \ll n L^{o(1)}m_A(u)m_B(v)+O_J(nL^{-J}),\qquad
 S_u(\theta)=\sum_a u(a)\!\!\sum_{\substack{U<p\le n/a\\p\ {\rm prime}}}
                                           \log p\,e(ap\theta), \tag{8}
\]
with just the divisor bounds on \(u,v\). By orthogonality
this suffices for the prime version of the deep integral.
The passage to \(\Lambda\) costs \(n^{11/12+o(1)}\):
there are at most \(n^{5/6+o(1)}\) product records with
a prime power of exponent at least two, each product with
multiplicity \(n^{o(1)}\); use Parseval and Cauchy.
For \(V\) use the three previously established full-matrix
mixed estimates, **before** their final gate. Their total
cost is \(n^{255/256+o(1)}\) with any \(u_0(a)v_0(b)\) as
above (Note 31, Section 5; Note 51, Section 8). This is
why we retain the \(\alpha\) factors for \(V\).

To include order tests one needs care: paying \(O(\log n)\)
per comparison would be too expensive. For any fixed pair
of labels, by Note 53, (3), all three \(|X_{a,b}|\) are at
most
\[
         \frac{n(a,b,n)}{ab}\, L^C\tau(a)^C\tau(b)^C .           \tag{9}
\]
Break ties in each comparison by ordering left and right
records with the appropriate priority. Partition this
ordered list into at most \(2K+2\) consecutive pieces
with at most \(2A/K+2\) left records each,
\(K=\lceil G^{10}\rceil\); for instance cut after each
\(\lceil 2A/K\rceil\) left records. Comparing piece
indices instead introduces at most \(O(AB/K)\) undecided
pairs. On these pairs the total absolute cost in (6)
is \(O_J(nL^{-J})\): for common divisors \(g>G\) apply (7)
and the trivial divisor moment on multiples,
\(\sum_{a\asymp A,\ g\mid a}\tau(a)^C\ll A\tau(g)^C L^{C'}/g\).
For \(g\le G\) use the bound \(G\) for the common gcd
when it is at most \(G\), then Cauchy with the divisor
moments on the full dyads. This costs
\(O(n L^{C'}G/\sqrt K)\). Here and below the elementary
divisor moments follow by domination with a fixed
divisor function \(\tau_h\), the number of ordered
factorizations into \(h\) positive factors, and harmonic
summation.

Comparing the piece indices costs \(O(\log K)=L^{o(1)}\)
by the binary comparison lemma (Note 51, Section 2):
fix the first different bit and enforce equality of the
preceding strings by averaging common independent signs
indexed by strings on both sides. Equality alone can be
treated the same way. This only inserts one-label
multipliers. Apply this argument a fixed number of times,
taking a union bound on all undecided pairs before using
the lemma. Increasing \(J\) if necessary proves (6)
given (8).

**Application to (4) and (3).** On unmarked labels in
one dyad we have for \(g\le G\), \(t\ge14/5\),
\[
 \begin{split}
 \frac1A\sum_{g\mid a}|\alpha(a)|
     &\ll\frac{\tau(g)}g L^{d-1+O(\varepsilon)+o(1)},\\
 \frac1A\sum_{g\mid a}|\alpha(a)|^t
     &\ll\frac{\tau(g)^t}g L^{\Psi(t)-1+O_t(\varepsilon)+o(1)} .
 \end{split}                                                     \tag{10}
\]
The first is Note 50, (8), with the unrestricted least-prime
slot. For the second use Note 60, (3), (4), (16). Its
nonnegative envelope \(E(a)\) satisfies \(|\alpha(a)|\le E(a)\),
\(E(gu)\le 2^{\omega(g)}E(u)\) and
\(\sum_{u\le Q,\ {\rm unmarked}}E(u)^t/u
\ll L^{\Psi(t)+O_t(\varepsilon)+o(1)}\), where \(\omega\)
counts distinct prime divisors. To recover the factor
\(1/L\), write \(a=gu\), insert \(\log u\gg L\), and split
it over exact prime powers \(p^h\) in \(u\). Unmarking
passes to divisors and \(E(u)\le2E(u/p^h)\). Sum first
using \(\sum_{p^h\le z}\log(p^h)\ll z\) and then use the
displayed harmonic bound on the remaining lists. This
proves (10).

Take \(b_0\ge t\) in (5). On a side tested for
\(|\alpha(a)|\ge D\), use the second bound of (10) with
factor \(D^{1-t}\) for the absolute mass. For \(j=1\) use
\(D=L^{x_t}\) and the first bound on the other side.
For \(j=2\) write \(Y=L^{2x_t}\). When \(|\alpha(a)|>Y\)
use \(D=Y\) there and \(D=1\) on the nonzero opposite
weights, which are integers. Otherwise split
\(1\le|\alpha(a)|\le Y\) in \(O_t(1+\log L)\) dyads
\([D,2D)\) and require \(|\alpha(b)|>Y/(2D)\).
Keep the exact product test by one further comparison,
omitting zero weights. The definition (2) now gives
\(n L^{G_j(t)-2+\xi}\) from (6), by choosing
\(\varepsilon\) small, \(J\) large. This proves (4)
since there are \(O(L^2)\) dyad pairs.

Apply the upstream marked estimate via Note 53, Corollary 2,
and its comparison for \(P\), **before** imposing any
amplitude test. This deletes the marked part to arbitrary
fixed log precision with \(k\) suitably fixed. For the
remaining tails use (4) with \(t>t_j\) sufficiently close
that \(jx_t<\gamma_j+\eta\) and \(G_j(t)<0\), taking
\(\xi<-G_j(t)\). Use either orientation and impose
earlier tests as masks to obtain a disjoint deletion.
This yields (3); the clipped comparison follows by the
unfiltered comparison of Note 53 and the triangle
inequality. No estimate of the remaining signed sum
by \(o(n)\) has been used.

## 3. The frequency estimates

We prove (8). Dyadic endpoints are immaterial. Superscript
stars on characters mean primitive; use conductor 1 for the
trivial primitive character. We need two versions of a hybrid
mean estimate. With \(T\ge1\), integers \(l\asymp Z\), and
\(D_\chi(t)=\sum_l c_l\chi(l)(l/Z)^{it}\), we use
\[
 \begin{split}
 \sum_{f\le F}\sum_{\chi\bmod f}^{*}\int_{-T}^T |D_\chi(t)|^2dt
       &\ll (Z+F^2T)\sum_l|c_l|^2,\\
 \sum_{\chi\bmod f}\int_{-T}^T |D_\chi(t)|^2dt
       &\ll (Z+fT)\sum_l|c_l|^2 .
 \end{split}                                                     \tag{11}
\]
For the first, at fixed coefficients expand primitive
characters by their Gauss sums and apply orthogonality
on the unit group after extension to all characters.
This bounds the discrete sum of squares by that over
reduced additive fractions of denominator at most \(F\).
Use the additive large sieve on an interval of length
\(H'\), with cost \(O(H'+F^2)\). For a single modulus
use residue orthogonality and Cauchy with cost \(O(H'+f)\).
To obtain the hybrid forms, majorize each integral by
\(O(T^2)\) times the integral in \(w\) of the squared
modulus of the sum restricted to \(w<\log l\le w+1/T\).
This follows by Plancherel and the Fourier transform of
an interval. Use \(H'\ll1+Z/T\); each term occurs over
length \(1/T\) in \(w\). The bounds also apply with
the integral over the line weighted by
\((1+|t|/T)^{-b}\), fixed \(b>1\), by dyadic summation.

Here is an elementary sparse variant for the long primes.
Write \(\nu=1/1000\). Suppose
\[
 n^{2/3}L^{-C}\le X\le n .
\]
For at most \(n^{1/50}\) pairs of a primitive character
\(\chi\) of conductor \(f\le Q\) and an integer unit interval
\(I=[j,j+1)\) meeting \( |t|\le 10Hn^\nu/f\), with no
repetition of a pair, we have
\[
 \sum_{(\chi,I)}\sup_{t\in I}
    \left|\sum_{X\le p<2X} c_p\chi(p)(p/X)^{it}\right|^2
                        \ll X\sum_{X\le p<2X}|c_p|^2/\log p .    \tag{12}
\]
All \(p\)'s are prime. To verify (12) take a point in
each closed interval and split according to the parity
of \(j\). The times belonging to the same character
are now at least one apart. By duality it suffices
to bound
\[
   \sum_{X\le p<2X}\log p\left|\sum_i z_i\chi_i(p)(p/X)^{it_i}
                              \right|^2\ll X\sum_i |z_i|^2 .
\]
This is a sieve-weight version of the Halász–Montgomery
argument. Let \(D=n^{1/100}\). Use on positive integers \(l\)
the majorant
\[
   \log(2X)\,\psi(l/X)
                 \left(\sum_{d\mid l,\ d\le D}\lambda_d\right)^2 ,
\]
where \(\psi\) is nonnegative smooth, compactly supported
in \((1/2,3)\), and at least one on \([1,2]\).
Take real \(\lambda_1=1,\ |\lambda_d|\le\tau(d)\) with
\(\sum_{d,e\le D}\lambda_d\lambda_e/[d,e]\ll1/\log D\);
brackets are lcm. Explicitly put
\(B=\sum_{r\le D}\mu^2(r)/\varphi(r)\gg\log D\),
\(x_r=\mu(r)/(B\varphi(r))\) and
\(\lambda_d=d\sum_{d\mid r,\ r\le D}\mu(r/d)x_r\).
Then \(|\lambda_d|\le d/\varphi(d)\),
and the quadratic form equals
\(\sum_{r\le D}\varphi(r)x_r^2=1/B\).

For two different primitive characters their product
with one conjugated is nonprincipal modulo the lcm.
On multiples of \([d,e]\) its partial sums are \(O(\sqrt{f_i f_j} L)\)
by Pólya–Vinogradov; if the multiplier is a nonunit
they vanish. This bound holds for an imprimitive product
as well, by removing the extra prime divisors from its
primitive character sum, using \(\tau(h)\le2\sqrt h\)
for the extra modulus \(h\). Partial summation therefore
costs per pair at most
\[
       D^2 L^{O(1)}\sqrt{f_i f_j}(1+|t_i|+|t_j|)
       \ll D^2 L^{O(1)}\sqrt Q H n^\nu \ll n^{0.53}.
\]
For identical primitive characters the product is the
unit indicator. Denote the periodic mean of
\({\bf1}_{(l,f)=1}(\sum_{d\mid l,\ d\le D}\lambda_d)^2\)
by \(b_f\); by positivity \(0\le b_f\le1/B\). Summation
over multiples of \([d,e]\) and inclusion-exclusion for
the unit indicator give a main term
\[
       b_f X\log(2X)\int\psi(u)u^{i(t_i-t_j)}du
\]
and error \(O(D^2 L^{O(1)}\tau(f)(1+H n^\nu))\),
again at most \(O(n^{0.53})\). Indeed rounding each
progression to its integral costs the supremum plus
total variation of the smooth factor. The main term
is \(O(X/(1+|t_i-t_j|)^2)\), with bounded row sums
after division by \(X\). Even all the errors per row
sum to \(O(n^{0.55})\). This proves (12).

Consequently for any family of at most \(L^C\) prefixes
\(J'\) of the prime dyad we have
\[
   \sum_{(\chi,I)}\sup_{t\in I}\max_{J'}
      \left|\sum_{p\in J'}\log p\,\chi(p)(p/X)^{it}\right|^2
                            \ll X^2(1+\log L)^2.                \tag{13}
\]
Indeed use binary blocks of the partition at all endpoints,
padding to a power of two. Each prefix uses at most one
block at any level. Apply Cauchy over the levels, then
(12) with \(c_p=\log p\) on each block separately;
\(\sum_{X\le p<2X}\log p\ll X\). Both the sparse restriction
and the control of maxima in (13) will be important.

## 4. Mellin decomposition and primitive blocks

It suffices to estimate (8) on prime dyads \(p\asymp X\)
with \(AX\ge nL^{-C_1}\) for a sufficiently large fixed
\(C_1=C_1(J)\). Indeed smaller products are at most
\(4nL^{-C_1}\); the product coefficient at \(l\)
is at most \(L\tau(l)^2\) in modulus. Parseval and
Cauchy give the required error. Thus
\(n^{2/3}L^{-C_1}\le X\le n/A\) on retained dyads, and
there are \(O_J(1+\log L)\) of them for each \(A\).
All these primes exceed \(Q\). Partition the label dyad
into \(O(L^{C_2})\) successive intervals of length at most
\(A L^{-C_2}\), for \(C_2=C_2(J)\) sufficiently large.
On each such interval \(I_i\) use a common prime prefix
\(J_i\) in the dyad, imposing \(ap\le n\) at the upper
endpoint. The lost products lie within \(O(nL^{-C_2})\)
of \(n\). Their squared coefficient sum is \(O(n L^{C-C_2/2})\)
by Cauchy and the fourth-moment divisor bound for the
coefficients on the full range. This is harmless, again
by Parseval, taking \(C_2\) large. All constants in
polynomial log losses below may depend on these two fixed
choices. We cannot henceforth afford polynomial log losses
in the main bound on the low denominators.

On the retained dyad write \(N=AX\) and denote the resulting
wave on \(r/s+\beta\) by \(S_s(r,\beta)\), where \(r\) runs over
the units modulo \(s\). Group \(S\le s<2S\) dyadically,
\(s\le Q\), and use \(T=1+H/S\). The following estimate
holds for any coefficients supported in \(N\le l\le4N\):
\[
 \int_{|\beta|\le H/(sn)}
          \left|\sum_l c_l e(l\beta)\right|^2d\beta
      \ll \frac1N\int_{\mathbb R} w_T(t)
                   \left|\sum_l c_l(l/N)^{it}\right|^2dt,\qquad
                 w_T(t)=(1+|t|/T)^{-20}.                       \tag{14}
\]
For a proof insert a fixed smooth compactly supported
\(\psi\) equal to 1 on \([0,\log4]\) in log coordinates
and invert \(\psi(u)e(\lambda e^u)\) at \(u=\log(l/N)\).
Here \(\lambda=N\beta,\ |\lambda|\le T\).
For \(|t|\le C T\) in this inverse integral, Plancherel
in \(\lambda\), changing variables \(z=e^u\), followed
by Plancherel in \(u\) bounds the squared integral by
a constant times the right-hand integral before the
Jacobian \(1/N\). This uses bounded support in \(u\)
and \(w_T\gg1\) on that range. For \(|t|>CT\) with
\(C\) sufficiently large, the transform kernel is
\(O_j(|t|^{-j})\) by nonstationary phase, uniformly for
\(|\lambda|\le T\). Cauchy with weight \(w_T\) and
\(j=20\) suffices even after integration over an
interval of length \(2T\). This proves (14) without
an \(n^\epsilon\) enlargement of the main frequency range.

Use normalized counting measure on the unit group;
write \(C_{s,\chi}(\beta)\) for the Fourier coefficient
of \(S_s(r,\beta)\) at the character induced by \(\chi\)
primitive of conductor \(f\mid s\). Put \(m=s/f\).
For \(g=(a,s)\), \(d'=s/g\), the rational phase is
\(e(r(a/g)p/d')\). Only \(f\mid d'\), that is \(g\mid m\),
can contribute, by averaging over the kernel of reduction
to the units modulo \(d'\). The Gauss factor has modulus
at most \(\sqrt f/\varphi(d')\): extending a primitive
character to modulus \(d'\) gives zero unless \(d'/f\)
is squarefree and coprime to \(f\), and otherwise the
unnormalized modulus is \(\sqrt f\). This follows by
inclusion-exclusion on the extra primes and additive
orthogonality over the lifts. All formulas include the
trivial group.

Define
\[
 \begin{split}
 F_{\chi,m,g,i}(t)
    &=\sum_{\substack{a\in I_i,\ g\mid a\\(a/g,m/g)=1}}
               u(a)\chi(a/g)(a/A)^{it},\\
 P_{\chi,i}(t)
    &=\sum_{p\in J_i}\log p\,\chi(p)(p/X)^{it}.
 \end{split}
\]
The first sum retains the label dyad. The condition at the
primes of \(f\) is enforced by \(\chi\); the displayed
coprimality then imposes exactly \((a,s)=g\). In particular
at fixed \(m,g,i\) the extra restriction is independent of
the primitive conductor. Taking the Fourier coefficient
by the substitution \(r\mapsto r(a/g)p\) in the units
modulo \(d'\) and using (14) gives
\[
 \int |C_{s,\chi}(\beta)|^2d\beta
 \ll L^{o(1)}\frac{f}{s^2 AX}
       \int w_T(t)
         \left(\sum_{g\mid m}g\sum_i
                  |F_{\chi,m,g,i}(t)P_{\chi,i}(t)|\right)^2dt.  \tag{15}
\]
The \(\beta\) integral here and below is on the arc.
We used \(d'/\varphi(d')\ll 1+\log L\). The same formulas
hold for the second wave with its own dyad.

Let \(C_{s,f}\) be the coefficient vector at primitive
conductor \(f\), with unnormalized counting norms.
Set
\[
 B_{s,f,p}^2=\varphi(s)\int\|C_{s,f}(\beta)\|_p^2d\beta,\qquad
 E_f=X^{-2}\sum_{\chi\bmod f}^{*}\int w_T(t)^{1/2}
                                     \max_i|P_{\chi,i}(t)|^2dt.
\]
The letter \(p\) in the norm subscript is an exponent.
Equations (11) and the long prime range give, for fixed \(S\),
\[
              \sum_{f\le2S}E_f\ll L^C,                        \tag{16}
\]
since \(S^2T\ll QH\ll n^{2/3}L^2\). Here one can sum
over the prefixes, paying a polynomial log loss.
From (15) and \(\sum_i|F_{\chi,m,g,i}|\ll A L\tau(g)/g\)
we get
\[
            B_{s,f,2}^2\ll \frac{n L^C \tau(m)^C}{m}E_f.       \tag{17}
\]
Indeed \(\varphi(s) f/s^2\le1/m\) and \(AX\le n\).
For \(m\le n^{1/30}\) we have also
\[
            B_{s,f,4/3}^2\ll \frac{n L^C \tau(m)^C}{m}E_f.     \tag{18}
\]
To verify this, put \(Z=A/g\) and fix \(m,g,i,f\).
We have
\[
 \sum_{\chi\bmod f}^{*}
       \sup_t w_T(t)|F_{\chi,m,g,i}(t)|^4
                \ll \tau(g)^C L^C (Z^2+fT)Z^2
                \ll \tau(g)^C L^C Z^4 .
\]
A unit-interval first-derivative bound for the supremum
majorizes the left side by integrals of the fourth powers
of the polynomials and their derivatives with \(w_T\).
Apply the second part of (11) to their squares. The product
coefficients at \(l\asymp Z^2\) are bounded by
\(O(\tau(g)^2\tau_4(l))\), also for the differentiated
polynomials since \(|\log(a/A)|\ll1\).
Finally \(fT\ll H\) and \(Z\gg n^{1/4-1/30}\).
Use Minkowski to put the \(L^2_\beta\) norm inside
\(\ell^{4/3}\) and apply (15), taking the sums in \(g,i\)
outside. Place \(w_T^{1/4}F\) in the supremum just proved,
\(w_T^{1/4}P\) in the time \(L^2\) norm, and apply Hölder
with exponents 4 and 2 to the product on the character
list. Summing over \(i\) and \(g\mid m\) proves (18).

## 5. The high reduced denominators

Write \(r_0=s/(s,n)\). On \(r_0\ge n^{1/60}\) use the
high-denominator estimate of Note 51, Sections 2–4,
which allows arbitrary \(n^{o(1)}\) short coefficients,
arbitrary individual prime weights of that size and the
separate intervals here. It costs \(n^{239/240+o(1)}\)
even after summing over the polynomially many in \(L\)
intervals \(I_i\). In this invocation both actual
dyadic waves are used, including the phase \(e(-n\theta)\).

For \(L^{K_0}<r_0<n^{1/60}\) we need a version with only
logarithmic losses. First discard the components with
\(m=s/f>n^{1/30}\). Indeed \(m\mid n r_0\), so
\((m,n)>n^{1/60}\). For fixed \(m\) sum (17) over
\(s=mf\) in the dyad using (16), then use
\[
    \sum_{\substack{m\le Q\\(m,n)>n^{1/60}}}\tau(m)^C/m
                      \ll n^{-1/60+o(1)}
\]
by extracting the common divisor. These components have
total squared norm at most \(n^{1-1/60+o(1)}\) by
orthogonality over the primitive conductors. Use Cauchy
against the other wave, whose full squared norm is
\(O(nL^C)\) by Parseval and disjointness of the arcs.

On the units modulo \(s\) the pairing matrix has entries
\[
  \frac1{\varphi(s)}\sum_{r\bmod s}^{*}
                   \chi(r)\chi'(r)e(-nr/s).
\]
The characters are pulled back from their primitive
conductors \(f,f'\). Its \(\ell^2\) operator norm is one
by Plancherel, and each entry is \(O(r_0^{-1/2}(1+\log L))\)
by the Gauss bound modulo \(r_0\). More precisely the
entry is zero unless the product character descends to
\(r_0\). Thus
\[
        f\mid [f',r_0],\qquad f'\mid [f,r_0] .
\]
In particular for fixed \(f\) at most \(\tau(r_0)^2\)
conductors \(f'\) can pair, since both reduced factors
in the quotient \(f/f'\) divide \(r_0\); likewise with
the roles exchanged. Interpolation between the entry
and operator bounds gives \(\ell^{4/3}\) to \(\ell^4\)
norm \(O(r_0^{-1/4} L^{o(1)})\) also for each submatrix.

For fixed \(s\), by (18), the absolute value of the
resulting pairing after integration is at most
\[
  \ll r_0^{-1/4} L^{o(1)}\tau(r_0)^2
     \left(\sum_f B_{s,f,4/3}^2
                 \sum_{f'} (B'_{s,f',4/3})^2\right)^{1/2},
\]
with the retained components only. Here we used Cauchy
in \(\beta\) and the row and column degree bounds; the
prime on \(B'\) denotes the opposite wave. The factor
\(e(-n\beta)\) has modulus one. Sum the squared norms
over \(s\) by (18), (16) and \(\sum_{m\le Q}\tau(m)^C/m\ll L^{C'}\).
This costs \(O(nL^{C'})\) on either side, including dyadic
summation. Since \(\tau(r_0)^2\ll r_0^{1/8}\), we may take
\(K_0\) sufficiently large to make the whole contribution
\(O_J(nL^{-J})\), allowing extra log powers for all dyads.
In particular the potentially much larger \(\tau(s)\)
does not appear in the degree loss.

## 6. The low reduced denominators

For \(r_0\le L^{K_0}\) we will bound the sum of the squared
norms on one side by
\[
     \sum_{\substack{s\le Q\\r_0\le L^{K_0}}}\sum_{f\mid s}
               B_{s,f,2}^2
       \ll n L^{o(1)}m_A(u)^2+O_{J'}(nL^{-J'})                   \tag{19}
\]
for any fixed \(J'>0\), for the wave of Section 4 on
one prime dyad. In particular **all** denominator dyads
are included without a factor \(L\) in the first term.
This will finish (8) by orthogonality, Cauchy, and the
\(O_J(1+\log L)\) prime dyads on either side, taking the
saving in all error estimates sufficiently large.
The trivial upper bound for \(m_A(u)\) is \(O(L)\).

Let \(\mathcal M\) be the set of possible \(m=s/f\)
in (19). Every \(m\) divides \(n j\) for some \(j\le L^{K_0}\).
Consequently, for any fixed \(C\),
\[
  \sum_{m\in\mathcal M}\frac{\tau(m)^C}m\ll L^{o(1)},\qquad
  \sum_{m\in\mathcal M,\ m>G}\frac{\tau(m)^C}m
                                      \ll_{J'}L^{-J'}.           \tag{20}
\]
Indeed write \(m=u'v'\) with \(u'\mid n,\ v'\le L^{K_0}\).
Use the tilted sum from (7) and the estimate
\(\sum_{v'\le L^{K_0}}\tau(v')^C/(v')^{1-1/\log L}
\ll (1+\log L)^{C'}\). Thus (17) and (16) already
handle \(m>G\), allowing any fixed log losses.

In (15) the range \(|t|>T n^\nu\) is negligible:
use \(w_T\ll n^{-10\nu}w_T^{1/2}\) there, then
(17) with this extra saving and (16). In the rest put
a pair \((\chi,I)\) on a list \(\mathcal H\) if \(I\)
is an integer unit interval meeting \(|t|\le T n^\nu\)
and at some point of \(I\)
\[
                  |F_{\chi,m,g,i}(t)|> A n^{-\nu}               \tag{21}
\]
for some of our data with \(s=mf,\ m\le G,\ g\mid m\).
Include each pair once, in one list across all \(S\).
The interval meets the time range in (12), since
\(f\le s<2S\). On intervals outside the list, the
\(g,i\) sum in (15) costs at most
\(A n^{-\nu+o(1)}\max_i |P_{\chi,i}(t)|\), using
\(G=n^{o(1)}\). Thus (17) with a factor
\(n^{-2\nu+o(1)}\) and (16) handle this part too.

We check \(\#\mathcal H\le n^{1/50}\).
For each fixed \(m,g,i\), sum the unit-interval
suprema of \(|F|^{10}\) over primitive conductors through
\(Q\) and intervals meeting \(|t|\le 10H n^\nu\).
As in the fourth moment for (18), the first-derivative
bound and (11), now for fifth powers in the first
inequality there, give
\[
 \ll \tau(g)^C L^C \left((A/g)^5+Q^2 H n^\nu\right)(A/g)^5
             \ll A^{10} n^{o(1)} .
\]
We used \(g\le G\), \(A\gg n^{1/4}\) and the independence
of the coefficients from \(f\) in Section 4. Hence
(21) can occur for at most \(n^{10\nu+o(1)}\) pairs
even after summing over all \(m,g,i\), proving the claim.

On \(\mathcal H\) do not pay for the number of label
intervals, or take a bound with a divisor factor in \(s\).
For fixed \(m\le G,\ g\mid m\), (5) gives
\[
          g\sum_i|F_{\chi,m,g,i}(t)|
                             \le A\tau(g)^{b_0}m_A(u).
\]
Thus summing the contribution of (15) on these intervals,
including the factor \(\varphi(s)\), at **fixed** \(m\)
over the allowed \(s=mf\), gives at most
\[
 \ll L^{o(1)}\frac{\tau(m)^C}{m}\frac{A}{X}m_A(u)^2
      \sum_{(\chi,I)\in\mathcal H}
          \sup_{t\in I}\max_i |P_{\chi,i}(t)|^2
       \ll n L^{o(1)}\frac{\tau(m)^C}{m}m_A(u)^2 .              \tag{22}
\]
Here a primitive character specifies the denominator
uniquely once \(m\) is fixed; the prefixes do not depend
on the denominator. We used (13), which holds on this
entire list, not just at one denominator scale. The
first part of (20) now proves (19). This finishes
the proof of the theorems.

## Inputs and scope

* **Provenance of (3).** The preliminary deletion uses
  Note 53, Corollary 2, hence the upstream Lean
  [marked-row estimate](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1569-L1592).
  The [Chowla inputs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1394-L1396)
  include a [major-arc bilinear estimate](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/ChowlaMajorArcBilinearForm.lean#L2549-L2556)
  using the [primitive Dirichlet critical-line theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/ChowlaMajorArcRoughMoebius.lean#L6-L22).
  This is the [migrated source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/lakefile.toml#L34-L41)
  of [Levent Alpöge with Claude](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L1-L22),
  via the theorem New.grh. We cite, not rebuild, that
  dependency. Separately the unfiltered comparison uses
  the classical Vinogradov–Korobov zeta estimate via
  Note 52. Neither the marked-row estimate nor the
  critical-line theorem is used to prove (4) for a
  given unmarked set or to prove (6), (8) and (19).
* The original marking and separated decompositions
  are upstream: [PR 8794](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794)
  and [PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933).
  For the mixed part we use the full separated-multiplier
  bounds as recorded in Note 31, Section 5, and Note 51,
  Section 8, before their final gate; original mixed
  source SHA-256 7bb37e0a99ebda6a7580076ea16bdac48400b383f16208905738e298ec0acfb8.
* The sparse prime bound uses classical sieve and
  large-value methods; compare the use of duality followed
  by sieve weights in [Granville, Harper, Matomäki and
  Radziwiłł, p. 8](https://dms.umontreal.ca/~andrew/PDF/HalaszInShorts2018v4.pdf#page=8).
  Equations (11)–(13) are included to specify the joint
  modulus/time range and the log budget. No priority
  claim is made for those techniques.
* Note 50, (8), unmarked dyads, SHA-256
  fd905d8b6565f9ce0f784d940449946ad8185ceadfc6720a9ad6788b5de34c09;
  Note 51, Sections 2–4 and 8, SHA-256
  d105e4839429b4922852a462e15629c37f2cb44951233699cc19b8c097a86804.
  The high-denominator interpolation is from that paper;
  we need the extra conductor restriction for a log-scale
  cutoff and a different low-denominator estimate.
* Note 53, (3) and Corollary 2, SHA-256
  0c361573ada7d91c076918c7cc2805c65675950439e53456ceb597add253b3ff;
  Note 55, Section 2, SHA-256
  0111878c67202c8c6f8944c3f35e816b34fffbb005cd612063108eec3ffdce46;
  Note 60, thresholds, harmonic moments and physical
  sharpness, SHA-256
  9f13b0adaebf5efc0d9ca851818ca9b56d7013e6a68e6948481c592ecbab8286.

These are paper arguments, not a full Lean verification.
We have not proved B22 or Goldbach. The remaining question
is cancellation among the retained terms of (3), even on
the original separated gate without any further tests.

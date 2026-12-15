# The complete contrast at the cube-root boundary

**Research note 78.** 15 December 2026 UTC. AI-assisted paper draft.

For the original separated B22 sums over even targets,
the full squared distance of the bilateral Vaughan and
von Mangoldt sequences is
\(N^{7/3}(\log N)^{31+o(1)}\). The mixed sequence
can replace the von Mangoldt one. We also show that
the squared norm of the bilateral sequence is
asymptotic to the **sum** of this distance squared and
the von Mangoldt squared norm. This gives a stronger
lower bound even on the bilateral sequence itself.
In contrast with the high Fourier peaks of Note 77,
the new main contribution to the distance comes from
denominators just **above** the original cube-root
cutoff. We use the external primitive Dirichlet
critical-line theorem [D].

## 1. Three sequences

Use \(N\le n\le2N\) integral, \(L=1+\log N\),
\(e(t)=\exp(2\pi i t)\) and the circle of mass one.
Write \((a,b)\) for gcd. Set
\[
 \begin{split}
 U_n&=\lfloor n^{1/16}\rfloor,\qquad Q_n=\lfloor n^{1/3}\rfloor,
 \qquad \gamma_n=256 Q_n\lfloor\log_2(n+2)\rfloor^2/n,\\
 F_n&=U_n\lfloor n^{111/256}\rfloor,\quad
 D(a)=\sqrt{F_n/a},\qquad h_n=\tfrac12(1+\log n)^{3/50}.
 \end{split}
\]
All reduced fractions of denominator \(q\le Q_n\)
are given arcs of radius \(\gamma_n/q\); write
\(W_n\) for their union. Use the weights
\[
 \alpha_n(a)=-\sum_{d\mid a,\ d\le U_n}\mu(d),\qquad
 R_a^0=\Lambda,\qquad R_a^1=\mu_{>D(a)}*\Lambda_{>D(a)}*{\bf1},
\]
where \(*\) is Dirichlet convolution and
\({\bf1}\) is constant one. For \(i,j\in\{0,1\}\)
take
\[
 \begin{split}
 X_{ij}(n)&=\sum_{a,b}^*\alpha_n(a)\alpha_n(b)
      \int_{\mathbb T\setminus W_n}e(-n\theta)
          T_a^i(\theta)T_b^j(\theta)\,d\theta,\\
 T_a^i(\theta)&=\sum_{U_n<k\le n/a} R_a^i(k)e(ak\theta).
 \end{split}                                                       \tag{1}
\]
The star takes exactly the ordered pairs
\(n^{1/4}<a,b\le n^{1/3}\) with
\(|\log(b/a)|>2h_n\). All offsets are included.
Set
\[
 S=X_{00},\qquad M=X_{01}=X_{10},\qquad V=X_{11},\qquad
 \widehat X(\xi)=\sum_{\substack{N\le n\le2N\\2\mid n}}
                         X(n)e(n\xi).
\]
These sequences are real by reflection.
Below, \(\lesssim\) allows a factor
\(O_\epsilon(N^\epsilon)\) for every \(\epsilon>0\);
\(\ll\) does not.

We write \(\preccurlyeq\) for an upper bound
allowing a factor \(O((1+\log L)^C)\) for a fixed
constant \(C\), and \(\succcurlyeq\) for the reverse.

Write \(\|X\|^2=\sum_{N\le n\le2N,\ 2\mid n}|X(n)|^2\).
All coefficients in the following statements are
fixed, and may be complex.

**Theorem.** Use [D]. Put \(\mathfrak D=\|V-S\|^2\).
Then
\[
 \begin{split}
       N^{7/3}L^{31}\ &\preccurlyeq\ \mathfrak D\
                              \preccurlyeq\ N^{7/3}L^{31},\\
       \|M-S\|^2&\preccurlyeq N^{7/3}L^{30}.
 \end{split}                                                       \tag{2}
\]
For \(z\ne0\),
\[
      \|zV+wS+vM\|^2
                   \sim |z|^2\mathfrak D+|z+w+v|^2\|S\|^2.        \tag{3}
\]
In particular \(\|V-M\|^2\sim\mathfrak D\) and
\(\|V\|^2\sim\mathfrak D+\|S\|^2\).
We do not determine the size of the last summand.
Our asymptotic splitting is relative to the **sum**
of the two energies, not an additive error
\(o(\mathfrak D)\) if \(\|S\|^2\) is much larger.

By [E] (Note 77), for each of \(Z=V-S,V-M\)
the fraction of the full Fourier energy on
\(|\widehat Z|>cN^{3/2+\eta}\) is
\(L^{-3+o(1)}\) for fixed \(c>0,\ 0<\eta<35/1536\).
Thus even a sharp logarithmic exponent for those
peaks alone misses the main contribution.

## 2. A short-arithmetic reduction

Set \(Y=N^{1/3},\ F=F_{2N}\). Use the coefficients
of [T] (Note 70), (2), with the logarithm separated:
\[
 \begin{split}
 K_{a,q}&={\mu(q/(q,a))\over a\varphi(q/(q,a))},
                       \qquad Z^0_q(a,z)=K_{a,q},\\
 Z^1_q(a,z)&=K_{a,q}
       -\sum_{\substack{j\le D(a)\\q\mid aj}}
                  {\mu(j)\over aj}(z-\log a-\log j)
       +\sum_{\substack{j,k\le D(a)\\ q\mid ajk}}
                  {\mu(j)\Lambda(k)\over ajk},\\
 W^i_{a,q}(\beta)&=\sum_{m=1}^n Z^i_q(a,\log m)e(m\beta).
 \end{split}                                                       \tag{4}
\]
Write \(H^{ij}_{q,n}\) for the sum over the same
weighted pairs as in (1) with the integral replaced by
\[
   \int_{\mathcal R_{q,n}} e(-n\beta)
                    W^i_{a,q}(\beta)W^j_{b,q}(\beta)\,d\beta .
\]
Here \(\mathcal R_{q,n}\) is the full circle if
\(q>Q_n\), and otherwise omits only
\(\|\beta\|\le\gamma_n/q\). Denote by \(H^{ij,*}_{q,n}\)
the choice of full circle regardless of \(q\). Use
\(c_q(m)=\sum_{t\bmod q}^{*} e(-mt/q)\), the star
denoting reduced numerators.

For the centered convolution let \(p_0(k)\) equal
\(\log k\) at primes, zero elsewhere. Define
\[
 \begin{split}
 X_{a,n}(m)&=\sum_{k>U_n,\ ak=m}p_0(k)
                        -\sum_{q\le Q_n} K_{a,q}c_q(m),\\
 \mathcal C(n)&=\sum_{a,b}^*\alpha_n(a)\alpha_n(b)
                  \sum_{m=1}^{n-1}X_{a,n}(m)X_{b,n}(n-m).
 \end{split}
\]
By [T], (5), and [A] (Note 69), (3),
\[
 X_{ij}(n)=\mathcal C(n)
       +\sum_{q\le F} c_q(n)
           \big(H^{ij}_{q,n}-{\bf1}_{q>Q_n}H^{00}_{q,n}\big)
       +E_{ij}(n),\qquad \sum_{n=N}^{2N}|E_{ij}(n)|^2\lesssim N^2 .
                                                                    \tag{5}
\]
As in [V] (Note 74), Section 7, the records of
[T] use each divisor \(m\) with coefficient
\(-\mu(m)\) active at \(n\ge m^{16}\), and the two
separated log-ratio intervals. To see (5) explicitly,
the full-circle \(00\) coefficient uses the scalar
\(n-1\). In the central integral of [A], (3), replace
\(\int_0^n e(x\beta)\,dx\) by \(\sum_{m=1}^n e(m\beta)\).
The difference is \(O(1)\) by the geometric formulas,
and both have absolute integral \(O(L)\). Summing
with \(|c_q(n)|\le(q,n)\) and
\(\sum_a|\alpha_n(a)K_{a,q}|\lesssim1/q\)
costs \(\lesssim1\) per target. This gives (5).

We use two consequences. With \(\|\cdot\|_{\rm v}\)
denoting supremum plus total variation on \([N,2N]\)
over the integers,
\[
     \|H^{ij}_{q,\cdot}\|_{\rm v}
       +\|H^{ij,*}_{q,\cdot}\|_{\rm v}\lesssim N/q^2.             \tag{6}
\]
This is the proof of [F] (Note 72), (13)–(14),
before subtraction: the sum over labels of the
variation norms of the affine coefficients in (4)
is \(\lesssim1/q\) by harmonic sums over multiples
of \(q\) and the monotone divisor cutoffs. The gates
for fixed labels and short divisors are intervals.
Each of the four scalar integral kernels from weights
\(1,\log m\) has variation norm \(\lesssim N\):
on the whole circle by monotonicity of convolution,
and on the central interval by the geometric and
Abel bounds, as in that proof. All statements permit
further interval cuts in \(n\).

If coefficients \(A_q(n)\) with \(q\le F\) have
\(\|A_q\|_{\rm v}\lesssim N/q^2\), fold them
at parity: for \(r\) odd put \(B_r=A_r+A_{2r}\),
for \(r\) even put \(B_r=2A_{2r}\), with missing
terms zero. Then
\[
 \left\|\sum_q c_q(n) A_q(n)\right\|^2
     =\sum_{\substack{N\le n\le2N\\2\mid n}}\sum_r
                      \varphi(r)|B_r(n)|^2+O_\epsilon(N^{2+\epsilon}).
                                                                    \tag{7}
\]
Indeed \(c_q(2m)=c_q(m)\) for \(q\) odd,
\(c_{2r}(2m)=c_r(m)\) for \(r\) odd and
\(c_{2r}(2m)=2c_r(m)\) for \(r\) even. On any
integer interval the sum of \(c_r(m)c_s(m)\)
differs from the interval cardinality times
\({\bf1}_{r=s}\varphi(r)\) by
\(O(rs\tau(r)\tau(s))\), by the divisor expansions
and the complete-period orthogonality of the
reduced fractions. Partial summation costs in total
\(\lesssim N^2\sum_{r,s\le F}1/(rs)\lesssim N^2\).
The same discrepancy estimate for a single product
will be used without parity as well.

## 3. A logarithmic estimate with a denominator window

For fixed \(n\) define
\[
 J^{ij}_q(z,z')={q^2\over L^2}
       \sum_{a,b}^*\alpha_n(a)\alpha_n(b)
                         Z^i_q(a,z)Z^j_q(b,z').
\]
Uniformly for \(1\le R\le F,\ |z|,|z'|\le2L\)
we claim
\[
 \sum_{R\le q\le 2R}{|J^{ij}_q(z,z')|^2\over q}
      \preccurlyeq
       \begin{cases} L^{27},&i=j=1,\\ L^{26},&\text{otherwise}.\end{cases}
                                                                    \tag{8}
\]
We prove this in Sections 3–4. Unlike [E], this
requires the original **discrete** label sums at
denominators up to \(F\). It also saves one logarithm
by the denominator window.

Write \(a=m l\) on the first wave, \(m\) the divisor
in \(\alpha_n(a)\), and similarly on the second.
Split by the three terms of \(Z^1\) or the sole
\(K\) term of \(Z^0\). Each wave has multiplier \(q/L\).
For a non-\(K\) wave sum \(\mu(m)\mu(j)/(mlj)\),
up to sign, with either the extra log factor
\(z-\log a-\log j\), or the sum over \(k=p^b\)
weighted by \((\log p)/p^b\). In either case the
divisibility condition is \(q\mid mljk\), taking
\(k=1\) in the first case. A \(K\) wave uses
\(\mu(m)/(ml)\) with the factor
\(\mu(q/(q,ml))/\varphi(q/(q,ml))\). The frequency
coordinates on a wave are
\[
    t,\theta,\phi\quad\text{dual to}\quad
    x=\log a,\ y=\log m,\ v=\log j
\]
with \(v,\phi\) omitted for a \(K\) wave. They
are angular as in [E]. To obtain absolutely convergent
Dirichlet series, multiply the gate function by
\(\exp((x+y+v)/L)\), omitting \(v\) if absent,
and insert the inverse damping in the summand.
Use the gate with no lower cuts in \(y,v\):
\[
 y\le\log(n^{1/16}),\quad v\le(\log F_n-x)/2,\quad
      \tfrac14\log n<x\le\tfrac13\log n,
\]
with the second condition if applicable. On a marked
wave (\(k>1\)) also impose \(x\le\log F_n-2\log k\).
Use the separation \(|x-x'|>2h_n\) across the two
waves. Include the normalized linear polynomial
\((z-x-v)/L\) in the first kind of non-\(K\) gate.
For \(K\) retain \(1/L\), and for marked waves
retain \((\log p)/(L p^b)\) separately.

Convolve this damped function in all its real
coordinates with fixed smooth probability bumps
of radii \(\varepsilon=L^{-B}\), \(B\) a sufficiently
large fixed constant. We justify errors here to
avoid any power of \(L\) lost at integer cutoffs.
An individual wave, with absolute values, in the
slightly enlarged gate has sum
\(\ll L^{C_0}\tau(q)^{C_0}\) for some fixed \(C_0\),
including the multiplier \(q\). This follows by
summing \(\tau(f)^{O(1)}/f\) on multiples \(f\)
of \(q\) in polynomial ranges, or by
\(|q a K_{a,q}|\ll\tau(q)(q,a)\). Away from
boundary strips of width \(O(\varepsilon)\)
the change costs this bound times \(O(\varepsilon)\)
per wave. For the strips, bound one copy of the
pair in the squared sum absolutely by these
divisor estimates. In the remaining copy one may
bound the unrestricted wave the same way for a
one-wave boundary. On summing the restricted wave
over \(q\) with \(1/q\), its factor \(q{\bf1}_{q\mid f}\)
costs only \(\tau(f)^{O(1)}\) including the previous
divisor weights. The \(K\) factor similarly costs
\(L^{O(1)}\tau(a)^{O(1)}\) by expanding \((q,a)\).
For the coupled boundary \(|x-x'|\approx2h_n\),
a direct removal of both divisibilities
at once would leave a common divisor, so we give
that estimate separately below.

For each single boundary one obtains a saving
\(O(\varepsilon^{1/2})\) before fixed powers of \(L\):
sum with harmonic weights and fixed divisor powers
over the variable \(m,a,j\) or \(k\) respectively
within relative \(O(\varepsilon)\) of its cutoff,
using Cauchy and the dyadic divisor bound of [E],
Section 3. Each such variable is at least a fixed
positive power of \(N\) there; for \(a\) count its
factorizations by a divisor bound.

For the coupled strip, at fixed \(a,b\) first sum
out the remaining divisor variables on each wave
absolutely. Apart from \(1/a,1/b\), their costs
including \(q\) are at most
\(L^{C_0}\tau(qa)^{C_0}(q,a)\) and similarly for \(b\):
sum over multiples of \(q/(q,a)\) in \(jk\), or
use the \(K\) estimate. The sum over \(q\) then
costs at most
\[
 L^{O(1)}\tau(ab)^{O(1)}(a,b)
\]
by expanding both gcds and summing on common
multiples. Write \(a=g a', b=g b'\), \(g=(a,b)\).
This leaves harmonic weights on \(g,a',b'\)
times divisor powers. In either orientation the
larger reduced label is at least
\(\exp(2h_n-O(\varepsilon))\), larger than every
fixed power of \(L\). Sum first over that label,
in a relative \(O(\varepsilon)\) interval at the
other label times \(\exp(2h_n)\). The same Cauchy
argument gives the required saving. This proves
the smoothing assertion, taking \(B\) large after
all fixed divisor exponents are chosen.

We give the transform calculation. Use the inverse
sign convention so that the summation variables
have negative imaginary exponents. Before imposing
any \(q\)-conditions the Dirichlet factors are
\[
 {\zeta(1+1/L+i't)\over
         \zeta(1+2/L+i'(t+\theta))\zeta(1+1/L+i'\phi)},
                      \qquad i'=\sqrt{-1},                       \tag{9}
\]
omitting the last zeta factor on a \(K\) wave.
Truncate all frequencies at \(L^{B+10}\) using
the bumps. The error in (8) is negligible: before
the truncation the absolute Dirichlet sums at
fixed \(q\), with the \(q\) factors, are bounded
by \(L^{O(1)}\tau(q)^{O(1)}\) by harmonic sums
with damping, also for \(K\). For fixed \(k\)
one may include \((q,k)\) in this bound, then
sum the weights \(\Lambda(k)/(Lk)\) for
\(k\ll N\), at cost \(L^{O(1)}\tau(q)^{O(1)}\).
All untransformed gate \(L^1\) norms cost fixed
powers of \(L\), and the bumps have arbitrarily
rapid decay beyond their reciprocal scale.

Let \(D_L(t)=\min(L,1/|t|)\), with value \(L\)
at zero. On this polynomial frequency range,
\[
 \begin{split}
   |\zeta(1+1/L+i't)|&\preccurlyeq 1+D_L(t),\\
   |1/\zeta(1+b/L+i't)|&\preccurlyeq
                 \min(1,|t|+1/L)\qquad (b=1,2).
 \end{split}
\]
For the first estimate use sum-integral comparison
beyond \(2+|t|\), with error \(O(1)\) by the
derivative bound. For the second use the simple
pole near one, and farther away partial summation
with the exponential decay of \(M_1\) in [E],
(5), truncating at a sufficiently large power of
\(2+|t|\).

Now \(y\) integration gives a factor at most
\(O(D_L(\theta))\), and \(v\) integration gives
\(O(D_L(\phi))\) with an endpoint phase that
replaces \(t\) in the label integral by
\(w=t-\phi/2\). The polynomial in \(v/L\) just
adds bounded multipliers and a linear polynomial
in \(x/L\), by explicit integration. In particular
the \(\phi\)-factor together with its reciprocal
zeta costs only \(\preccurlyeq(1+|\phi|)^{-1}\).
Use \(w=t\) when \(\phi\) is absent. The two \(x\)
integrals are bounded, as in [E], (10), by a
constant times
\[
 K_L(w,w')=D_L(w)D_L(w')
          +D_L(w+w')(D_L(w)+D_L(w')) ,
\]
since the remaining exponential damping and
polynomial factors have bounded variation and
supremum in \(x\). The marks only shorten the
intervals. For individual waves the remaining
density, up to \(\preccurlyeq\), is therefore
\[
 \begin{split}
 R(t,\theta)&=D_L(\theta)(1+D_L(t))
                         \min(1,|t+\theta|+1/L),\\
 d\lambda_i&=
 \begin{cases}
 R(t,\theta)\,dt\,d\theta\,d\phi/(1+|\phi|),&\text{non-}K,\\
 R(t,\theta)\,dt\,d\theta/L,&K .
 \end{cases}
 \end{split}                                                       \tag{10}
\]
Indeed the \(1/L\) for a \(K\) wave has not been
used yet. The scalar for a mark is treated below.
The full product
\[
       d\lambda=K_L(w_1,w_2)K_L(w_3,w_4)\prod_{i=1}^4d\lambda_i
\]
on the truncated box has mass \(\preccurlyeq1\).
To see this, note that
\[
       R(t,\theta)\ll D_L(\theta)+D_L(t)/(1+|\theta|).            \tag{11}
\]
This follows by bounding the minimum by
\(O(\min(1,|\theta|+1/L)+\min(1,|t|+1/L))\).
For fixed \(w\) integrate in \(\theta\) and then
in \(t\), with \(\phi=2(t-w)\), or use
\((1+D_L(w))/L\ll1\) for a \(K\) wave. Finally
each \(K_L\) has mass \(\preccurlyeq1\) on the
enlarged box.

To sum the squares, split \(q=h r\) as in [E],
Section 3, with \(h\) squarefull and \(r\) squarefree,
coprime to \(h\). Fix \(h\le2R\); the scalar \(R\)
in the window of (8) is distinct from (10). Majorize
that window by a fixed nonnegative smooth bump
in \(\log(q/R)\) supported on a slightly larger
interval. Extend to all subsets of primes up to
\(2R\) outside \(h\) with the bump present, then
invert the bump in an extra frequency \(\rho\),
of measure \(O_C((1+|\rho|)^{-C})\,d\rho\) for
each \(C\). The extension is made on nonnegative
squares before expansion. For \(p\mid r\) unmarked
in a wave, the local factor after extraction of
(9) is
\[
       p^{-i't}-p^{-i'(t+\theta)}-p^{-i'\phi}
                       +O(1/p+(\log p)/L),                      \tag{12}
\]
where \(\phi=0\) for \(K\). Indeed in the
divisibility case multiply the series with
\(p\mid mlj\) by \(p\) and divide by its unrestricted
factor; the only terms needed are the three single
assignments, higher powers costing \(O(1/p)\).
Removing the three small real shifts costs
\(O((\log p)/L)\). For \(K\) the two assignments
to \(ml\) remain and the case \(p\nmid ml\)
has multiplier \(-p/(p-1)\). At a prime power
\(p^a\Vert h\) the ratio with the \(p^a\) multiplier
is \(O((a+1)^C)\), by summing the geometric tails
of total valuation at least \(a\), or also valuation
\(a-1\) with the extra \(1/(p-1)\) in the \(K\) case.

For a marked prime \(p\) with \(k=p^b\), the
local bound at \(p^a\Vert q\) allows an extra
factor \(p^{\min(a,b)}\), by exactly the same
calculation. If \(p\mid h\) this costs, after
summing \((\log p)/(L p^b)\), at most
\(O((a+1)^C\log p/L)\). If \(p\mid r\) it costs
\(O(\log p/L)\) and the prime also pays \(1/p\)
from the subset weight. For \(p\nmid q\) the
total summed cost is bounded by
\(\sum_{p^b\ll N}(\log p)/(L p^b)\ll1\).
More precisely, group coincident marks across
the four waves, choose presence or absence of
each outside \(h\), then sum absolute marked costs
after estimating the unmarked Euler product.
Repeated present marks pay \(1/p\) once and one
\(\log p/L\) per wave. The same uniform bound
works for all resulting interval cuts.

Reverse frequencies for conjugates. As in [E],
(8)–(9), we take absolute values only after
summation over unmarked subsets. The product
is bounded by \(O(\tau(h)^C)\) times
\[
 \exp\left(\sum_{p\le 2R}{1\over p}
        \Re\left[p^{-i'\rho}\prod_{i=1}^4
          (p^{-i't_i}-p^{-i'(t_i+\theta_i)}-p^{-i'\phi_i})
              \right]\right).                                   \tag{13}
\]
Indeed the errors in (12) sum to \(O(1)\) with
\(1/p\), by Mertens' estimate. The missing primes
and the four marks are harmless as in [E], and
\(\sum_{h\ {\rm squarefull}}\tau(h)^C/h<\infty\).
Since (13) is \(O(L^{81})\), we may truncate
\(|\rho|\le L^{B+10}\) at negligible cost.

## 4. The shifted resonance

Let \(H=\max(1,\log(2R))\le L\).
Apply [E], (11), with upper integration limit \(H\)
instead of \(L\); its proof costs only
\(O(1+\log\log L)\) additively, also when the
entire range is below \((\log L)^2\) in log
coordinates. As there, outside \(O(1)\) logarithmic
length of scales \(x\in[1,H]\), the linear forms
of size \(\le1/x\) in this expansion are exactly
those belonging to their rational span. We may
adjoin the coordinate forms \(\theta_i\) in making
this classification. Use the quotient by that
span. The signed count is now the constant
coefficient of
\[
 X^b\prod_{i=1}^4(1-X^{a_i}-X^{c_i}),\qquad
 b=\rho+\sum_i t_i,\quad a_i=\theta_i,\quad c_i=\phi_i-t_i,
                                                                    \tag{14}
\]
where the symbols on the right denote their
images in the quotient.

We need a slight refinement of [E], (12). Call a
slot a repetition if \(a_i=c_i\ne0\). If at least
two are not repetitions, Hölder gives a bound
\(\sqrt{19\cdot33}<26\), using the fourth moments
in [E], Section 4. If exactly one is not, then
either it is a single monomial of modulus one
and Hölder suffices, or it has three distinct
exponents. In the latter case the other three
slots have total absolute coefficient sum at most
27 before collecting terms, but their subset sums
have at least four distinct values: adjoining a
nonzero element enlarges the union of a finite
nonempty set with its translate by at least one.
At least one assignment cannot contribute, so
the bound is 26.

In the remaining case count subsets of the four
nonzero \(a_i\) summing to \(-b\). Without the
full subset the signed sum is at most \(1+4\cdot6=25\).
With it there are no contributing triples and the
contributing pairs are complements of zero-sum
pairs. Three zero-sum pairs already force either
three copies of \(a\) and one of \(-a\), or two
of each: this follows by grouping values up to sign.
The count in these two cases is at most 28 and
33 respectively; for the first there is no empty
subset. With at most two zero-sum pairs the bound
is 25. Thus any count above 26 obeys, in the
quotient,
\[
     \theta_i=\phi_i-t_i=\epsilon_i z_*,\qquad
       \rho+\sum_i(t_i+\theta_i)=0,\qquad
                 \epsilon_i\in\{-1,1\}.                          \tag{15}
\]
One must not insist that the signs balance: the
shift in (14) allows a three-to-one split.

Put \(r=\max_i|\theta_i|\) in the actual variables,
and let \(\Delta\) be the least possible maximum
error in the finitely many equations (15), allowing
real \(z_*\). As in [E], bounded linear combinations
give \(\Delta\ll1/x\) at every exceptional scale.
When \(x<1/r\) all \(a_i=0\) in the quotient and
the count is at most one. Therefore (13) is at most
in the \(\preccurlyeq\) convention
\[
 H^{26}\min(1,\max(H^{-1},r))^{25}
                 \max(1,\min(H,1/\Delta))^7 .                   \tag{16}
\]

Consider \(\Delta\le\delta\), with dyadic radii
from \(1/H\) to one. For \(r\le10\delta\)
the suppression pays for the entire excess in
(16), using the bounded mass of (10)–(11) and the
bump. Otherwise restrict to \(r\asymp r_0\)
dyadically. The possible \(z_*\)'s are covered by
\(O(r_0/\delta)\) intervals of length \(\delta\).
In each choice and sign pattern the four
\(\theta_i\) lie in specified intervals of length
\(O(\delta)\) with \(|\theta_i|\asymp r_0\); also
\(\rho\) lies in an interval of length \(O(\delta)\)
given the other coordinates. This yields five
length factors \(\delta\) before paying for the
number of choices.

For a non-\(K\) slot, given \(\theta_i,w_i\),
we have \(\phi_i=2(t_i-w_i)\), and
\[
               |t_i-2w_i-\theta_i|\ll\delta .
\]
By (11) the integral in \(t_i\) over the resulting
interval costs
\[
       \preccurlyeq \delta/r_0+1/(1+r_0),
\]
even dropping \(1/(1+|\phi_i|)\). It costs only
\(O(\delta/r_0)\) on \(|t_i|\ge r_0/C\), with
a sufficiently large fixed \(C\), by (11).
For a pair of non-\(K\) slots we therefore gain
at least one additional power of \(\delta\) up to
powers of \(1/r_0\) when \(r_0<1\). Indeed, if
both \(t_i\)'s are small, then for one of the
slots \(|w_i|\gg r_0\). Keep its \(t_i\) fixed
and integrate the corresponding \(w_i\) over
length \(O(\delta)\), using
\[
 K_L(w_i,w_j)\ll r_0^{-1}
             \big(D_L(w_j)+D_L(w_i+w_j)\big)
\]
there: one of \(|w_j|,|w_i+w_j|\) is \(\gg r_0\).
This costs \(\preccurlyeq\delta/r_0\) for the
pair of \(w\)'s. The integral over the small
\(t_i\) costs \(\preccurlyeq1\) by (11), since
\(|t_i|\ll r_0\). For the other slot simply
use the first displayed \(t_i\)-integral bound.
Together these bounds for a non-\(K\) pair are
\(\preccurlyeq\delta/r_0^2\).

For a \(K\) slot we have \(t_i=w_i\),
\(|t_i+\theta_i|\ll\delta\), hence
\[
                  R(t_i,\theta_i)/L
        \ll \delta^2 (1+1/r_0)/r_0
\]
by (10), since \(1/L\le\delta\).
Use just the bounded \(K_L\)-mass for a pair
with at least one such slot. Together with the
other slot this costs
\(\preccurlyeq \delta^2/r_0^2\) for \(r_0\ge1\)
and \(\preccurlyeq \delta^2/r_0^4\) for \(r_0<1\).
All estimates may use dyadic boxes with \(r\)
as lower-end scale and \(r>10\delta\); for fixed
comparability constants any region \(r\ll\delta\)
is already harmless by (16).

Combining the two pairs, five interval lengths,
and the \(O(r_0/\delta)\) choices, we get at
least \(\delta^6\), or \(\delta^7\) when any
slot is \(K\), with a factor bounded for \(r_0\ge1\)
and at worst \(O(r_0^{-8})\) below. The suppression
in (16) absorbs that factor. Dyadic summation in
(16) gives \(\preccurlyeq H^{27}\), or
\(\preccurlyeq H^{26}\) with a \(K\) slot. This
proves (8).

## 5. Upper bounds and the moving boundary

Expand \(Z^i_q(a,\log m)\) by affine interpolation
at \(z=0,L\). The two scalar weights \(1-\log m/L\)
and \(\log m/L\) on \(1\le m\le n\) have bounded
variation norm. Hence the absolute integral of
a product of the corresponding two geometric waves
in the definition of \(H^{ij}_{q,n}\) is
\(O(q/\gamma_n)\) if \(q\le Q_n\), and \(O(N)\)
otherwise, by Abel summation. It follows that
\[
 |H^{ij}_{q,n}|\ll {N^{2/3}\over q}
    \max_{z,z'\in\{0,L\}}|J^{ij}_q(z,z')|
       \begin{cases}1,&q\le Q_n,\\ L^2Y/q,&q>Q_n .\end{cases}     \tag{17}
\]
This jump of \(L^2\) is material. For example,
(8) implies uniformly in \(n\)
\[
 \begin{split}
 \sum_{q\le Q_n}\varphi(q)|H^{11}_{q,n}|^2
                           &\preccurlyeq N^{4/3}L^{28},\\
 \sum_{F\ge q>Q_n,\ q\ge YD}\varphi(q)|H^{11}_{q,n}|^2
                           &\preccurlyeq N^{4/3}L^{31}/D^2
                                       \qquad (D\ge1).
 \end{split}                                                       \tag{18}
\]
Sum at most \(O(L)\) windows in the first estimate
and a geometric series in the second. Both exponents
of \(L\) decrease by one if any wave is \(K\).
For \(q\asymp Y\) up to fixed log powers, the second
argument applies also to the whole-circle coefficient
regardless of any cutoff, with factor \(Y/q\)
as in (17).

Use (7), bounding the folded squares by the two
constituent squares up to a fixed factor. From
(5), (18) we get both upper bounds of (2). Moreover,
put
\[
       \mathcal U(n)=
          \sum_{Q_n<q\le YL} c_q(n) H^{11,*}_{q,n}.
\]
Then
\[
  \|(V-S)-\mathcal U\|^2+\|M-S\|^2
                            \preccurlyeq N^{7/3}L^{30}.           \tag{19}
\]
The upper cutoff \(YL\) can be replaced by \(YL^\delta\)
for any fixed \(\delta>0\), with exponent
\(\max(30,31-2\delta)\). In particular the new
scale in (2) cannot come from the interior side
of the original denominator cutoff.

## 6. A discrete-to-continuous computation above the cutoff

We next give the lower bound for \(\|\mathcal U\|^2\).
Use \(u=1/16,\ d=125/1536,\ U=n^u\),
\(D_0=\sqrt{F_n/n^{1/3}}\). The symbols
\(A,X,Y_0,T,\mathcal P,s,B,R\) **in Sections 6–7**
are as in [E], Section 5:
\[
 \begin{split}
  A&=(\log L)^{10},\quad X=L/(\log L)^{10},
             \quad Y_0=L/(\log L)^7,\quad T=X/A,\\
 \mathcal P&=\{p:\exp A<p\le\exp X\},\qquad
    s\ \text{squarefree on }\mathcal P,\quad \omega(s)\le1000\log L,\\
 N^u\exp(-Y_0)&\le B\le N^u\exp(1),\qquad
 N^{d+1/100}\le R\le N^{d+1/80}.
 \end{split}
\]
Here \(B,R\) are primes. Add a third prime \(C\) and put
\[
         2Y\le P=C B R s\le3Y,\qquad q=\nu P,\quad\nu=1,2.       \tag{20}
\]
The factorization with these named roles is unique,
since \(s=N^{o(1)}\) and the three prime ranges
are separated by fixed powers. In particular \(P\)
is odd and \(\varphi(P)\gg P\). We use
\[
 \begin{split}
 & C>\max_a D(a),\quad R>U,\qquad
           C B s\le N^{1/4-c_0},\quad C s U\le N^{1/4-c_0},\\
 & B s\le D_0 N^{-c_0},\qquad
              R B s\le N^{1/6-c_0}
 \end{split}                                                       \tag{21}
\]
for some fixed \(c_0>0\), and the corresponding
fixed-power gaps in the first two inequalities.
Indeed \(\max D(a)\le N^{63/512+o(1)}\),
\(1/3-u-d-1/80>63/512\),
\(1/3-d-1/100<1/4\) and \(u+d+1/80<1/6\).

Let \(x'=\log(D(a)/R)\) range over
\[
 I=[-r,(\log n)/24-r],\qquad r=\log(R/D_0),
\]
up to the original endpoint conventions. Put
\(\ell=\log(U/B)\). We claim for any subinterval
\(I'\subset I\), \(|z|\le2L\), and any fixed \(J>0\),
\[
 \begin{split}
 q\sum_{a:\ x'\in I'}\alpha_n(a) Z^1_q(a,z)
  ={}&-2\mu(B)\mu(R)\int_{I'}
          \mathcal A(z-\log F_n+\gamma_E;\ell,x')\,dx'\\
     &\quad+O_J(L^{-J}).
 \end{split}                                                       \tag{22}
\]
Here \(\mathcal A\) is **exactly** [E], (15),
including its dependence on \(\nu,s\). Thus the
new prime \(C\) disappears from the normalized
answer. We prove the identity; applying [E], (4),
directly at these large denominators would not
be justified.

For fixed \(v=q/(q,a)\), write
\[
 a Z^1_q(a,z)= f_v(x')={\mu(v)\over\varphi(v)}
     -\sum_{\substack{j\le D\\ v\mid j}}
          {\mu(j)\over j}(z-\log a-\log j)
     +\sum_{\substack{j,k\le D\\v\mid jk}}
                        {\mu(j)\Lambda(k)\over jk},
\]
where \(D=R\exp x'\) and \(\log a=\log F_n-2\log D\).
We have \(\|f_v\|_{\rm v}\lesssim1/v\) on this
real interval by the same multiple sums as in (6).
For \(v\mid2Bs\) we have, uniformly,
\[
                   f_v(x')\ll N^{-c_1}/v                          \tag{23}
\]
for some \(c_1>0\). Indeed \(v\) is squarefree
and \(D/v\) exceeds a fixed power by (21). The
sum of \(\mu(j)/j\) over \(v\mid j,\ j\le D\)
is \(\mu(v)M_v(\log(D/v))/v\) in [E] notation,
hence power-small by [E], (5). Its log-weighted
analogue is \(-\mu(v)/\varphi(v)\) up to a
power-small error with \(1/v\), by partial summation.
This cancels the first term. In the double sum use
the same small estimate for \(v/(v,k)\) and sum
\(\sum_{k\le D}\Lambda(k)(v,k)/k\lesssim1\)
in the subpower convention. Thus labels divisible
by both \(C,R\) can be discarded, since summing
the absolute mass with \(q/(av)=(q,a)/a\)
costs only divisor and logarithmic factors.

If \(C\nmid a\), only the \(K\) term of (4) occurs.
It satisfies
\[
          q K_{a,q}=-{C\over C-1}
                         (q/C)K_{a,q/C}.
\]
Extending the right side to \(C\mid a\) costs
\(\lesssim1/C\) by coprimality and summing multiples.
Now \(U<q/C\le N^{1/6}\), so this whole sum is
power-small by [P] (Note 73), (7), or the interval
discrepancy in [E], Section 2: the complete mean
vanishes.

For \(C\mid a,\ R\nmid a,\ B\nmid a\) split by
\(j=(a,\nu s)\). The fixed factor \(f_v\) has
\(q/v=Cj\). Treat \({\bf1}_{(a,\nu s)=j}\)
by inclusion-exclusion with \(w\) running through
multiples of \(j\) dividing \(\nu s\). We may
drop the restrictions at \(R,B\) on these artificial
multiples of \(Cw\), at error
\(\lesssim1/R+1/B\) after the \(Cj\) factor.
It remains to sum \(\alpha_n(a)/a\) over multiples
of \(Cw\). On any interval of the labels the
mean per unit \(da/a\) is
\[
   -{1\over Cw}\sum_{t\mid w}\mu(t)M_{Cw}(\log(U/t)).
\]
This follows by expanding the divisors \(m\le U\)
with \(t=(m,Cw)\) as in [E]; \(C>U\).
The normalized error after multiplication by
\(Cw\) is \(\lesssim Cw U N^{-1/4}\), power-small
by (21). The mean is also power-small by \(w=N^{o(1)}\)
and [E], (5). Partial summation with \(f_v\)
proves the required disposal.

On the remaining labels \(CB\mid a,\ R\nmid a\),
repeat the split at \(j=(a,\nu s)\), now with
\(q/v=CBj\). After inclusion-exclusion we need
multiples of \(G=CBw,\ j\mid w\mid\nu s\).
Dropping \(R\nmid a\) with \(f_v\) held fixed
costs \(\lesssim1/R\), also for the corresponding
complete means. For each of these artificial
multiples we may replace the integrality conditions
by their complete densities on every label interval,
discarding the part of the expansion of \(\alpha_n\)
in which \(B\nmid m\). The error is \(O(N^{-c_2}/G)\)
before multiplication by \(q f_v\), for some \(c_2>0\).
Here are details.

Write \(m=t l,\ t=(m,G)\), so \(t\mid Bw\)
and \((l,G)=1\) on nonzero terms. The actual sum
for this \(t\), including the weight \(1/a\), is
\[
    -{\mu(t)\over G}\sum_{\substack{l\le U/t\\(l,G)=1}}
             {\mu(l)\over l}\sum_{k:\ G l k\ \text{in interval}}1/k .
\]
The density replaces the inner sum by the log length
of the interval. For \(l\le N^\lambda\), with fixed
\(0<\lambda<c_0/3\), the total normalized error is
\(\lesssim G N^\lambda N^{-1/4}\), by unit
discrepancy. This covers every \(t\) containing
\(B\) since \(U/B=N^{o(1)}\). For larger \(l\)
fix \(k\) first and sum the coprime Möbius weight
on the resulting interval of \(l\), at cost
\(\lesssim N^{-\lambda/4}\) by [E], (5). The
harmonic \(k\)-sum is harmless; the same bound
applies to the density tail. The full density for
\(B\nmid t\) is negligible since \(U/t\ge N^{u-o(1)}\).
This proves the assertion. Partial summation again
allows \(f_v\).

We can now reassemble these complete densities.
In the mean with \(CB\mid a,\ B\mid m\) we may
restore the actual terms at \(R\mid a\), negligible
by (23). To see the absolute cost in the mean,
the divisor \(m\mid a\) has weight one in absolute
value, and averaging \((q,a){\bf1}_{m\mid a}\)
costs at most \(\tau(q)(q,m)/m\); the sum over
\(m\le U\) is subpower. At fixed \(x'\), write
\(m=B t l,\ t\mid\nu s,\ (l,q)=1\); here
\(t=(m/B,\nu s)\), and \(C,R>U\). The density of
\(CB\mid a,\ m\mid a\) is \(1/(CB t l)\).
Conditional on these multiples the average of
\((q/(CBt))f_{q/(q,a)}\) is exactly the initial
formula for \(G_{\nu R s/t}\) in [E], Section 2,
including its indicator term: the first mean
follows from Ramanujan orthogonality, and the
other two from the probabilities of
\(q\mid aj'\) and \(q\mid aj'k'\). Thus the
resulting density per \(da/a\) is
\[
       -\mu(B)\sum_{t\mid\nu s}\mu(t)
               M_q(\ell-\log t)\,G_{\nu R s/t}.
\]
Replacing the initial \(G\) by [E], (3), has
power-small cost as there. The extra prime \(C\)
has no effect on \(M_q\) at these arguments.
This is precisely the contribution retained in
[E], (16), with its \(B,R,s,\nu\); the indicated
ranges are admissible there, for instance taking
its \(\eta=1/200\). Finally \(|da|/a=2|dx'|\).
This proves (22).

## 7. The lower bound in a single denominator window

With \(\mathcal A\) as in (22), let
\[
 I_{\nu,s}(\ell;z,z')=
  \iint_{\substack{x',y'\in I\\|x'-y'|>h_n}}
 \mathcal A(z-\log F_n+\gamma_E;\ell,x')
 \mathcal A(z'-\log F_n+\gamma_E;\ell,y')\,dx'\,dy'.
\]
The suppressed parameters include \(n,R\).
Two applications of (22) to the fibers of the
separation gate give
\[
 {q^2\over4n} H^{11,*}_{q,n}
    ={1\over n}\sum_{m=1}^{n-1} I_{\nu,s}(\ell;\log m,\log(n-m))
                                            +O_J(L^{-J}).        \tag{24}
\]
Indeed the full-circle integral is exact positive-index
convolution. The absolute masses in the two interval
substitutions cost only fixed powers of \(L\):
for the discrete measure use the divisor bound
of Section 3 and \(\tau(q)\le L^{O(1)}\) on (20);
for the model use [E], (15), and \(3^{\omega(s)}\le
L^{O(1)}\).

Take the same nonnegative \(w_s\) as in [E], (19),
and put \(D_*=T^{33}/X^2\). We claim, for every
\(n\in[N,2N]\),
\[
 \sum_{P\ {\rm in}\ (20)}{w_s\over P}{P^2\over4n}
          \big(H^{11,*}_{P,n}+H^{11,*}_{2P,n}\big)
                                           \le -c_3 D_*          \tag{25}
\]
for a fixed \(c_3>0\). We spell out the changes
from [E], Sections 6–7. First the prime \(C\)
occurs only in the external weight of the model
by (24). Its harmonic sum is
\[
 \int_0^{\log(3/2)}
      {dz\over\log(2Y/(BRs))+z}+O(N^{-c_4})
       ={\log(3/2)\over \log(2Y/(UR))}
                 +O(Y_0/L^2)
\]
with a fixed \(c_4>0\), by [D] at conductor one.
The integral has variation plus supremum \(O(1/L)\)
in \(\ell\) on the original \(B\)-interval. Hence
the further \(B\)-sum with weight \(1/B\) may use
the measure \(d\ell/(\log U-\ell)\) of [E], (27),
with its same power-small error. In fact (24)
involves only shifted \(M_\nu\) in \(\ell\)
with variation and supremum bounded by a fixed
power of \(L\), also after integrating and averaging
in \(m\). The errors are negligible by
\(\sum_s w_s/s\ll T^5\), [E], (20).

For fixed \(R\) split the product into full rectangle
minus near strip as in [E]. The full rectangle
contributes \(O(T^5)+o(1)\) by [E], (18), and
the two \(O(1/L)\) densities. Use the decomposition
\(\mathcal A=-C'\mathcal B+\mathcal B_{\log}
+\mathcal C_1+\mathcal D_1\) of [E], (17), with
\(C'=z-\log F_n+\gamma_E\); here \(\mathcal C_1\)
is unrelated to the centered convolution (5).
In the strip the leading coefficient of
\(\mathcal B\) times \(\mathcal B\), including
the two densities and the \(m\)-average, equals
\[
        {(\log n-\log F_n+\gamma_E)^2 \log(3/2)
                   \over(\log U)\log(2Y/(UR))}+O(Y_0/L).
\]
This uses the bounded first and second absolute
averages of \(\log(m/n)\) and \(\log(1-m/n)\).
The leading quantity is positive and \(\asymp1\),
independent of \(\ell,s,\nu\). The error costs
\(O(Y_0D_*/L)=o(D_*)\) by [E], (23), applying
Plancherel first in \(x'\) to the interval kernel
and Cauchy with its **absolute** multiplier. That
estimate also bounds all remaining terms not
involving \(\mathcal C_1\) by \(O((X+1)D_*/L)\).
Those with \(\mathcal C_1\) cost \(O(h_nD_*/L)\)
by [E], (24), and the operator norm \(2h_n\).
As in [E], (25), all these norm bounds and the
leading strip identity apply on the actual intervals
up to negligible errors, since the translated
centers have fixed power margins at the two ends
in \(x'\), and \(\log s=o(Y_0)\).

Thus [E], (22), gives a strip contribution
\(\gg D_*\) for \(\nu=1\), and \(\ge-o(D_*)\)
for \(\nu=2\), before subtraction. The latter now
has multiplier \(1/4\), not \(1/2\), by (24).
The harmonic \(R\)-sum has mass \(\asymp1\).
This proves (25).

By [E], (20), and the two prime windows,
\[
           \sum_{P\ {\rm in}\ (20)}w_s^2/P
                         \ll {Y_0\over L^2}{T^{33}\over X}.
\]
Cauchy in (25) therefore gives
\[
 \begin{split}
 \sum_{P\ {\rm in}\ (20)}\varphi(P)
          |H^{11,*}_{P,n}+H^{11,*}_{2P,n}|^2
        &\gg {N^2\over Y^2}\,{L^2 T^{33}\over Y_0 X^3}
                        \succcurlyeq N^{4/3}L^{31}.
 \end{split}                                                       \tag{26}
\]
Here \(\varphi(P)\gg P\) and \(P\asymp Y\).
Both terms occur together in the folded diagonal
of \(\mathcal U\) since \(P>Q_n\) and \(2P\le YL\).
Apply (7), sum (26) on even targets, and use
(19). This finishes the lower bound of (2).

## 8. The centered prime convolution tested near the boundary

To deduce (3), it remains to control the cross term
with \(S\). A uniform error of size \(N^{3/2+o(1)}\)
for the transform at a **single** numerator, as in
[F], is not enough at the present scale. We prove
an averaged estimate. Uniformly for
\[
         Y/3\le q\le 3YL,\qquad I_0\subset[N,2N]
                       \quad\text{an interval},
\]
we have, on **all** integer targets,
\[
   \sum_{n\in I_0}c_q(n)\mathcal C(n)
       =\varphi(q)\sum_{\substack{n\in I_0\\q>Q_n}}
                  H^{00,*}_{q,n}
            +O_\epsilon(N^{5/3-1/40+\epsilon}).                  \tag{27}
\]

We first smooth just the moving ratio gate, within
width \(\delta=N^{-3/8}\) in \(\log(b/a)\).
The cost in (27) is \(\lesssim N^{2-3/8}+Nq\).
Indeed for \(1\le m\le2N\)
\[
 |X_{a,n}(m)|\lesssim (a,m)/a,
 \quad \left|\sum_{m=1}^{n-1}X_{a,n}(m)X_{b,n}(n-m)\right|
                         \lesssim {N(a,b,n)\over ab}.
\]
For the first use
\(\sum_{s\le Q_n}(s,a)(s,m)/s\lesssim(a,m)\)
by expanding both gcds. For the second, each pair
of divisors \(d\mid a,f\mid b\) gives at most
\(O(N/[d,f])\) solutions since \(ab\ll N^{2/3}\),
and requires \((d,f)\mid n\). At each fixed pair
of labels the boundary test restricts \(n\) to
length \(\lesssim N\delta\), by the derivative of
\(g(n)=2h_n\). Expand \((a,b,n)\) over \(l\mid(a,b)\)
and \(|c_q(n)|\le(q,n)\) over \(d\mid q\).
For each \(l,d\) the cost on summing over \(n\)
is \(\lesssim N\delta(l,d)+ld\) before the
\(N/(ab)\) weight. The label sum \(1/(ab)\)
on \(l\mid a,b\) is \(\lesssim1/l^2\). This gives
the claimed error. On the right of (27) use
\(\sum_a |\alpha_n(a)K_{a,q}|\lesssim1/q\),
also with \(\alpha_n\) replaced by \(\tau(a)\);
the same length bound gives \(\lesssim N^2\delta/q\).

For each orientation convolve the positive half-line
gate, cut at \(3L\) on the irrelevant side, with a
smooth probability bump of radius \(\delta\).
Fourier inversion separates the labels by modulus-one
twists, leaving a phase \(\exp(\pm i'\tau g(n))\).
The absolute transform integral is \(O(L)\) by
the interval formula, and the part \(|\tau|>N^{39/100}\)
is negligible to any fixed power by smoothness.
The sign will be immaterial.

Use positive representatives of the phases in
\(c_q(n)=\sum_t^* e(nt/q)\), valid by symmetry.
For each \(t\), evaluate the physical convolution
over \(\theta=t/q+\beta,\ |\beta|\le1/2\) with
phase \(e(-n\beta)\), using the fixed physical
prefix \([1,2N]\) on both sides. This is exact
because the inputs are positive and \(n\le2N\).
Write \(D(\beta)=\sum_{m=1}^{2N}e(m\beta)\).
The wave of \(X_{a,n}\) is the sum of the main term
\[
             {\bf1}_{q>Q_n}K_{a,q}D(\beta)
\]
and the following three errors:
\[
 \begin{split}
 &\sum_{ak\le2N}p_0(k)e(ak\theta)-K_{a,q}D(\beta),\\
 &-\sum_{k\le U_n}p_0(k)e(ak\theta),\\
 &-\sum_{s\le Q_n} K_{a,s}
         \sum_{\substack{j\bmod s\ {\rm reduced}\\ j/s\ne t/q}}
                                     D(\theta-j/s).
 \end{split}                                                       \tag{28}
\]
There is no \(ak\le2N\) issue for the short
subtraction. The product of two main terms gives
the right side of (27) without its error, after
restoring the gate, by exact convolution of the
two geometric polynomials.

We give the estimates on the remaining products.
Split into \(T=1\) for \(|\beta|\le1/N\) and
dyadic \(T\) for \(T\le N|\beta|\le2T\), with
the last interval cut at \(1/2\). At a fixed
ratio twist each individual term is a sum of
fixed polynomials with interval tests in \(n\).
Indeed expand the divisors in \(\alpha_n\) and
use one record for the first error in (28) per
label and divisor, one per \(k\) for the second
error, one per \(s\) for the last; the main term
also has just one per label and divisor. The
tests are the label range, the divisor and short
prime cutoffs, \(s\le Q_n\) or \(q>Q_n\) as
appropriate, and \(I_0\). There are \(O(Y)\)
possible interval endpoints in total, coming
from the integer labels through \(Q_{2N}\), the
denominators through \(Q_{2N}\), and the smaller
cutoffs through \(U_{2N}\).

In a fixed dyadic tree on the target interval,
padded to a power of two, split every interval
into maximal dyadic nodes. At level \(j\), with
node length \(\asymp N/2^j\), at most
\(O(\min(2^j,Y))\) nodes occur, since each used
node has its parent crossing an interval endpoint
unless it is the root. Each record occurs in at
most two nodes per level. Write \(E_I(t,\beta)\)
for any one of the three errors summed on all
records assigned to node \(I\), including twists
and signs but not its node test. Similarly write
\(K_I(t,\beta)\) for the main term. At each
fixed level,
\[
 \begin{split}
     \sum_t^*\int_{\rm band}\sum_I |E_I|^2\,d\beta
                                &\lesssim qT,\\
     \sum_t^*\int_{\rm band}\sum_I |K_I|^2\,d\beta
                                &\lesssim N/(qT).
 \end{split}                                                       \tag{29}
\]
For the first error, randomize the nodes by
independent signs. In the signed sum the coefficients
per label have modulus \(\lesssim1\) by the divisor
bound and at most two occurrences per record, and
are independent of numerator and displacement.
Apply the first estimate of [A], (17), with \(G=1\),
the single prefix and each label dyad, whose
scale is \(O(Y)=O(q)\). Its extension to the
denominators here is exactly [T], Section 5:
\(q\le F\), with the prime-only choice allowed by
[A], (19), since the extra prime-power mass on
each long dyad fits the character estimate.
Taking expectations gives (29). For the second
error the absolute size summed over nodes is
\(\lesssim Y U_{2N}\ll N^{1/2}\) in the subpower
convention. For the main term the corresponding
bound is \(\lesssim |D(\beta)|/q\), proving the
second line.

For the third error the sum of the moduli over
the nodes is bounded in the same convention by
\[
    \sum_{s\le Q_{2N}} {1\over s}
       \sum_{\substack{j\bmod s\ {\rm reduced}\\j/s\ne t/q}}
                         |D(t/q+\beta-j/s)| .
\]
On a denominator dyad \(s\asymp S_0\), apart from
the closest point the weighted cost is
\(\lesssim S_0\) by spacing \(\gg1/S_0^2\), which
fits (29). For the closest term bound its square
by the sum of squares. For each \(s\), the count
of pairs \(t,j\) with
\(0<\|t/q-j/s\|\le H\) is \(O(qsH)\):
each nonzero numerator difference modulo \(qs\)
is a multiple of \((q,s)\) with at most that
multiplicity, even before reducedness. Thus up to
distance \(4T/N\) there are \(O(qS_0^2 T/N)\)
pairs on the dyad. Each costs \(O(N/S_0^2)\)
in the integrated square. For distance
\(\asymp H>4T/N\), each costs \(O(T/(NS_0^2 H^2))\);
summing these dyads also fits \(O(qT)\) up to logs.
This proves (29).

Finally on the intersection of a pair of nodes
the target sum of
\(e(-n\beta)\exp(\pm i'\tau g(n))\) is bounded by
the intersection length and by
\[
              \lesssim
       \begin{cases}
           N/\sqrt T,& T\le N^{2/5},\\
           N/T,& T>N^{2/5}.
       \end{cases}                                                \tag{30}
\]
For the first band use the trivial bound. Otherwise
if \(|\tau|\) is less than a sufficiently small
constant times \(T\), the phase derivative in cycles
is monotone at distance \(\gg T/N\) from the integers;
this includes all \(T>N^{2/5}\) for large \(N\).
Use the first derivative test. In the remaining
case the absolute second derivative is
\(\asymp|\tau|N^{-2}L^{-47/50}\); the second
derivative test gives
\(\lesssim\sqrt{|\tau|}+N/\sqrt{|\tau|}\),
which suffices.

At two fixed levels, say with \(k\) the finer,
each fine node meets only one coarse node. Cauchy
over nodes and then over \(t,\beta\) in (29) thus
costs at most an extra factor
\(O(\min(2^k,Y)^{1/2})\) times the maximum target
sum. For \(T\le N^{2/5}\), this product of extra
factor and target cost is
\[
            \lesssim 2^{k/2}\min(N/2^k,N/\sqrt T)
                            \ll N/T^{1/4}.
\]
For larger \(T\) use \(N\sqrt Y/T\).
The two-error terms therefore cost respectively
\(\lesssim Nq T^{3/4}\) and \(\lesssim Nq\sqrt Y\),
both within (27). For the mixed terms replace
\(qT\) by \(\sqrt N\) by (29), also sufficient.
Summing the levels, bands and twists, and restoring
the sharp gate, proves (27).

## 9. Energy splitting

Set
\[
      S_0(n)=\mathcal C(n)
            +\sum_{s\le Q_n}c_s(n)H^{00}_{s,n}.
\]
By (5), \(\|S-S_0\|\lesssim N\).
Using (27) and the divisor discrepancy in (7),
for each \(Y/3\le q\le3YL\) we obtain
\[
 \sum_{n\in I_0} c_q(n) S_0(n)
        =\varphi(q)\sum_{n\in I_0} H^{00}_{q,n}
                     +O_\epsilon(N^{5/3-1/40+\epsilon}).         \tag{31}
\]
Indeed for each \(s\) in the correction use (6)
and partial summation on the interval
\(s\le Q_n\). The total discrepancy costs
\(\lesssim\sum_{s\le Q_{2N}}qs N/s^2\lesssim q N\).
The diagonal at \(q\le Q_n\) complements (27)
at \(q>Q_n\).

For the sum on even targets replace \(c_q(n)\)
by half the sum of \(c_q(n),c_{q'}(n)\) on all
targets, where
\[
 q'=2q\quad(q\ \text{odd}),\qquad
 q'=q/2\quad(q\equiv2\bmod4),\qquad
 q'=q\quad(4\mid q).
\]
This is translation of every reduced fraction
by \(1/2\), a bijection, so \(\varphi(q')=\varphi(q)\).
All partners of terms of \(\mathcal U\) are within
the range of (31). Apply (31) with partial summation
against \({\bf1}_{Q_n<q\le YL}H^{11,*}_{q,n}\).
The total error in \(\langle\mathcal U,S_0\rangle\)
is
\[
          \lesssim N^{5/3-1/40}
               \sum_{Y\le q\le YL}{N\over q^2}
                       \lesssim N^{7/3-1/40}.
\]
The remaining terms are bounded by Cauchy over
\(n,q\) with weights \(\varphi(q)\). The first
squared sum is \(\preccurlyeq N^{7/3}L^{31}\)
by (18), the second is
\(\preccurlyeq N^{7/3}L^{30}\) by the same
estimate for \(00\), also after permuting partners.
So \(\langle\mathcal U,S\rangle=o(\mathfrak D)\)
by (2) and the negligible \(S-S_0\) contribution.
Here the inner product sums over the even targets.

It follows from (19) that
\[
    zV+wS+vM=z\mathcal U+(z+w+v)S+\mathcal R,\quad
             \|\mathcal R\|=o(\sqrt{\mathfrak D}),
             \qquad \|\mathcal U\|^2\sim\mathfrak D .
\]
Squaring gives (3). This last step does not require
any upper bound for \(S\), since for \(z\ne0\) the
displayed remainder is small compared to the norm
of the first two terms taken together.

## 10. Sources and scope

* [D] is the external primitive Dirichlet critical-line
  theorem including conductor one, OpenAI family
  384, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  We cite this input, not a new local rebuild.
* [A] Note 69, SHA-256
  e2766872185b2ed8976bf4e1d6ea3a290f3972fb63bf792a9d33a29b0a934ad1,
  supplies the centered convolution and local
  mean square. [T] Note 70, SHA-256
  9a15b1be4d1d872eeaa2e2f57723b278844aa3aad16936c93e9506a24e493b7e,
  supplies (5) and already gives a full contrast
  upper bound of power \(7/3\), with \(N^\epsilon\)
  loss.
* [F] Note 72, SHA-256
  05427dd1be7090bb0f5b0083afe145f5078476ca35ea07067d95537dc6d289f9,
  supplies the variation argument; [P] Note 73,
  SHA-256
  ce97619d38166291356ca28aef0c2a300b0183cf0cbe47230e4439b8092a5258,
  the interval discrepancy. [V] Note 74, SHA-256
  3139944f0bfa006a7e059ed9b6222bea4bce678a5c52b733d6493829e24a5654,
  already gives a matching lower power on contrasts.
* [E] Note 77, SHA-256
  27a129ced0e12c27dcbe85a1babd6e69ea18b0bfb89bde384017da0f6e262e02,
  supplies the unshifted local-factor method and
  the signed strip test for high Fourier values.
  It does not give a full logarithmic upper bound.
  Here we need the discrete shifted estimate (8),
  the third large prime in (20), and projection
  of the centered convolution in (27).
* For related methods compare A. Granville,
  D. Koukoulopoulos and J. Maynard, arXiv:1606.06781,
  on divisor-sieve moments, and A. Lartaux,
  arXiv:2102.06252, on two-divisor sums with
  characters. For a distinct prescribed-divisor
  calculation see B. Pouly, Hexagon 2611.01195v1.
  For the ordinary Goldbach error, which does not
  have the two short weights or the contrast here,
  see T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang,
  Hexagon 2612.01454v1, Theorem 1.1.

No leading constant is asserted for \(\mathfrak D\).
The splitting (3) does not determine either complete
single-branch squared norm in terms of \(N\) alone,
and it is not an estimate of the residual at every
even integer.

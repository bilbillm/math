# How wide are the large Fourier values of B22?

**Research note 76, revision 1.** 15 December 2026 UTC. AI-assisted paper draft.

For three complete separated B22 sums we determine
the power of the measure of the frequencies above
every fixed power threshold strictly between
\(N^{3/2}\) and the corresponding supremum power.
For two von Mangoldt weights there is an asymptotic
equivalent. Its constant involves a two-dimensional
torus even though the coefficient can have arbitrarily
many jumps. In particular the first absolute moment
on the high set has an extra logarithm. For the mixed
weight we use the jumps differently: a test at a
moving target forces a substantial frequency band
by a uniform quadratic estimate for the tail of
each rational contribution. We use the external
Dirichlet critical-line theorem [D] through earlier
bounds.

## 1. Definitions and results

For integers \(N\le n\le2N\) let \(L=1+\log N\),
\(e(t)=\exp(2\pi i t)\) and use probability measure
on \(\mathbb T=\mathbb R/\mathbb Z\). Set
\[
 \begin{split}
 u&=1/16,\qquad d=125/1536,\qquad
 U_n=\lfloor n^u\rfloor,\qquad Q_n=\lfloor n^{1/3}\rfloor,\\
 \gamma_n&=256 Q_n\lfloor\log_2(n+2)\rfloor^2/n,\qquad
 h_n=\tfrac12(1+\log n)^{3/50},\\
 F_n&=U_n\lfloor n^{111/256}\rfloor,\quad
 D(a)=\sqrt{F_n/a},\quad D_0=\sqrt{F_n/n^{1/3}}\asymp N^d.
 \end{split}
\]
Let \(W_n\) consist of the arcs of radius \(\gamma_n/q\)
at all reduced fractions of denominator \(q\le Q_n\).
For Dirichlet convolution, with \({\bf1}\) constant
one, put
\[
 \begin{split}
 \alpha_n(a)&=-\sum_{j\mid a,\ j\le U_n}\mu(j),\quad
 R_a^0=\Lambda,\quad R_a^1=\mu_{>D(a)}*\Lambda_{>D(a)}*{\bf1},\\
 T_a^i(\theta)&=\sum_{U_n<k\le n/a} R_a^i(k)e(ak\theta),\\
 X_{ij}(n)&=\sum_{a,b}^*\alpha_n(a)\alpha_n(b)
    \int_{\mathbb T\setminus W_n}T_a^i(\theta)T_b^j(\theta)
                         e(-n\theta)\,d\theta .
 \end{split}                                                       \tag{1}
\]
The star takes all ordered \(n^{1/4}<a,b\le Q_n\)
with \(|\log(b/a)|>2h_n\). No further filter is
imposed, and all offsets are retained. Write
\[
 \begin{split}
 S&=X_{00},\qquad M=X_{01}=X_{10},\qquad V=X_{11},\\
 \widehat X(\xi)&=\sum_{\substack{N\le n\le2N\\2\mid n}}
        X(n)e(n\xi),\qquad
 D_X(y)=\operatorname{meas}\{\xi:\ |\widehat X(\xi)|>y\}.
 \end{split}
\]
Let \(\lesssim\) allow a factor \(O_\epsilon(N^\epsilon)\)
for every fixed \(\epsilon>0\). The symbols \(\ll,\gg\)
and asymptotic equivalents do not allow this loss.
The three previously determined supremum powers are
\[
 \rho_S=77/48,\qquad \rho_M=1601/1024,\qquad
 \rho_V=2339/1536.
\]

**Theorem 1.** Use [D]. For each \(X\) in the following
display, take any fixed \(3/2<t<\rho_X\) and \(c>0\).
Then
\[
 \begin{split}
 D_S(cN^t)&\sim {A\over c}N^{\rho_S-7/8-t},\\
 D_M(cN^t)&=N^{\rho_M-7/8-t+o(1)},\\
 D_V(cN^t)&=N^{7/3-2t+o(1)} .
 \end{split}                                                       \tag{2}
\]
Here \(0<A<\infty\) is independent of \(t,c\).
It is given in (7) below. We assert no such constants
for \(M,V\).

**Theorem 2.** With the same input, for any fixed
\(3/2<t<\rho_S\) and \(p\ge0\), let
\(I_S(p,t)=\int_{|\widehat S|>N^t}|\widehat S|^p\).
Then
\[
 I_S(p,t)\sim
 \begin{cases}
 \dfrac{A}{1-p}\,N^{\rho_S-7/8+(p-1)t},&0\le p<1,\\[2mm]
 A(\rho_S-t)N^{\rho_S-7/8}\log N,&p=1,\\[1mm]
 C_p N^{p\rho_S-7/8},&p>1 .
 \end{cases}                                                       \tag{3}
\]
For \(p\ge2\) this is [P] (Note 73); we use its
formula for \(C_p\) also when \(1<p<2\).

For fixed complex coefficients not all zero, let
\(Z=z_S S+z_M M+z_V V\). Use only indices with
\(z_X\ne0\), and for a given \(t>3/2\) keep from
these only the ones with \(t<\rho_X\); call them
active. Exclude equality at a nonzero coefficient.
Let \(b_S(v)=\rho_S-7/8-v,\ b_M(v)=\rho_M-7/8-v\)
and \(b_V(v)=7/3-2v\). If there are active indices,
then for every fixed \(p\ge0\),
\[
 \int_{|\widehat Z|>N^t}|\widehat Z|^p
     =N^{\max_{X\ {\rm active}}\ 
         \max_{t\le v\le\rho_X}\{pv+b_X(v)\}+o(1)} .              \tag{4}
\]
If none are active, this integral is eventually
zero. At \(p=0\), (4) gives the power of the
measure itself. For instance when all three weights
occur and \(3/2<t<\rho_V\), \(V\) gives the larger
power below two and \(S\) above two, with equality
at two. If just \(M,V\) occur and \(3/2<t<\rho_V\)
the switch is at four.

These are frequency-set estimates, neither moments
of the scores of individual targets nor estimates at
each even integer. The threshold restriction matters.
No new full second moment upper bound is asserted.

## 2. The constant from the jumps

Write \(U_*=N^u,\ \kappa=2^u\), and take from [P]
\[
 K={(\log2)^2\over 2\pi^2\cdot256\cdot144},\qquad
 c_*=\tfrac12\prod_{\ell>2}(1-2/\ell^2+1/\ell^3),
\]
over odd primes. A random set \(B\) includes each odd
prime independently with probability
\((\ell-1)/(\ell^2+\ell-1)\). For a set of primes
\(B'\) let
\[
 \begin{split}
 m_{B'}(y)&=\sum_{\substack{j\le y\\
             \ell\nmid j\ \forall\ell\in B'}}\mu(j)/j,\\
 b(\lambda,x)&=m_B(x^u/\lambda)^2+
            \tfrac12 m_{B\cup\{2\}}(x^u/(2\lambda))^2,\\
 G(\lambda,w)&=\int_1^2 x^{2/3} b(\lambda,x)e(wx)\,dx .
 \end{split}                                                       \tag{5}
\]
Suppress the dependence on the prime set, using
\(B=B(q)\), the set of prime factors, when attached
to an odd squarefree \(q\). Distinguish these
\(m_{B'}\) from \(m_b\) for integer subscripts below.
Recall
\[
 C_p=2c_* K^p\int_0^\kappa\lambda^{1-p}
             \mathbb E\int_{\mathbb R}|G(\lambda,w)|^p\,dw\,d\lambda.
\]

At fixed \(\lambda>0\) all possible jumps in
\(1<x<2\) of \(b(\lambda,x)\) lie at
\(x_j=(j\lambda)^{16}\) for positive integers \(j\).
The even part has its jumps on the same grid,
with \(j\) even. Denote a jump (right minus left)
by \(\Delta_j b\). For \(\alpha,\beta\in\mathbb T\)
put
\[
 \begin{split}
 J(\lambda,\alpha,\beta)
 &=2^{2/3}b(\lambda,2-)e(2\alpha)
                  - b(\lambda,1+)e(\alpha)\\
 &\qquad-\sum_{1<x_j<2}x_j^{2/3}\Delta_j b\, e(j^{16}\beta).
 \end{split}                                                       \tag{6}
\]
The asserted constant is
\[
 A={2c_* K\over\pi}\int_0^\kappa
                \mathbb E\int_{\mathbb T^2}
                     |J(\lambda,\alpha,\beta)|\,d\alpha\,d\beta
                                                       \,d\lambda .\tag{7}
\]
Finiteness follows from the trivial supremum and
total variation bound \(O(\log^2(3/\lambda))\) for
\(b(\lambda,\cdot)\) on \([1,2]\), \(0<\lambda\le\kappa\),
by summing the absolute jumps before squaring.
Positivity follows by taking \(\kappa/2<\lambda<1\),
where \(b=1\) throughout.

**The packet formula.** By [P], (10)–(12), the
transform \(\widehat S\) differs by \(\lesssim N^{3/2}\)
uniformly from the following function \(\mathcal P\),
zero except on disjoint intervals. For each odd
squarefree \(q\le\kappa U_*\), put
\(\lambda=q/U_*\). At each center \(l/q+\nu/2\)
with \((l,q)=1,\ l\bmod q,\ \nu=0,1\), let
\(w\) be \(N\) times the signed displacement.
For \(|w|\le N^{1/6}/(2q)\), use
\[
 \begin{split}
 \mathcal P&={K N^{\rho_S}\over\lambda}G_{N,q}(w),\\
 G_{N,q}(w)&={1\over N}\sum_{n=N}^{2N}
                   w_{N,n} b(\lambda,n/N)e(wn/N),\\
 w_{N,n}&={(\tfrac1{12}\log n-(1+\log n)^{3/50})^2
                        \over 2\pi^2 K\gamma_n N^{2/3}} .
 \end{split}                                                       \tag{8}
\]
All integers appear here. The supremum and variation
of \(w_{N,n}\) are bounded absolutely, by [P], Section 4.
Hence by geometric summation
\[
           |G_{N,q}(w)|\ll {\log^2(3/\lambda)\over1+|w|},
                                                                    \tag{9}
\]
and similarly for \(G\) on the whole real line.

For fixed \(a>0,\ a\le\lambda\le\kappa\), uniformly
as \(|w|\to\infty\) within (8), we have
\[
     G_{N,q}(w)=
       {J(\lambda,w,\lambda^{16}w)\over 2\pi i w}
                            +o_a(1/|w|).                         \tag{10}
\]
To see this, first replace \(Q_n\) by \(n^{1/3}\)
in the weight at cost \(O_a(N^{-1/3})\). What remains
divided by \((n/N)^{2/3}\) differs from one by a
function with supremum and total variation \(o(1)\).
Indeed the numerator in \(w_{N,n}\) before division
varies relatively by \(O(1/L)\), the log floor in
the denominator jumps at most twice with the same
relative cost, and the ratio tends uniformly to
one by the value of \(K\). Thus the replacement
by \((n/N)^{2/3}\) costs \(o_a(1/|w|)\).
Riemann summation now costs \(O_a((1+|w|)/N)\),
also negligible since \(|w|\ll N^{5/48}/a\).
Integrate the limiting expression by parts on the
finitely many smooth pieces. The regular derivative
term after division by \(w\) is \(O_a(|w|^{-2})\)
by a second integration. This gives (10), including
one-sided endpoint weights.

## 3. The two limiting phases

Write \(R=N^{\rho_S-t}\) and \(w=Rv\).
The measure scale for (2) is \(U_*^2 R/N\).
By (9), on \(|\mathcal P|>cN^t\) we have
\[
        |v|\ll_c \lambda^{-1}\log^2(3/\lambda).
\]
Consequently the portion with \(\lambda<a\), after
division by the measure scale, is at most
\[
       \ll_c {1\over U_*}\sum_{q<aU_*}\log^2(3U_*/q)
                             \ll_c a\log^2(3/a),                 \tag{11}
\]
summing the \(2\varphi(q)\) intervals per denominator.
For \(\lambda\ge a\), restrict to a fixed compact
\(v\)-range containing the indicated support.
It lies within the packet for large \(N\), since
\(R=o(N^{5/48})\). Deleting \(|v|<a'\) costs
\(O(a')\) on the normalized scale.

For these compact ranges the measures
\[
 {1\over U_*^2}\sum_q\varphi(q)\,dv,\qquad
          (\lambda,B(q),v,Rv,\lambda^{16}Rv)
\]
with the last two coordinates read modulo one
converge weakly in the indicated variables to
\[
      c_*\lambda\,d\lambda\,d\mathbb P(B)\,dv\,d\alpha\,d\beta .
                                                                    \tag{12}
\]
Sum only over the odd squarefree \(q\) on this
range, and consider only finitely many prime
memberships; for (6) the primes up to \(\kappa/a\)
suffice. For the constant character this is [P],
(15), multiplying its weight by \(\lambda\).
For any fixed nonzero integer pair \(k,l\), test
against the character at \(Rv(k+l\lambda^{16})\).
Away from arbitrarily short fixed neighborhoods of
the finitely many roots of \(k+l\lambda^{16}\) this
integral in \(v\) tends uniformly to zero, first on
rectangles, then for continuous tests by approximation.
The neighborhoods cost arbitrarily little uniformly
in the limit by bounded weights. Trigonometric
approximation proves (12). In particular no
discretization of the fast phase in \(\lambda\)
is needed.

By (10), the limiting test for the superlevel set is
\[
       K|J(\lambda,\alpha,\beta)|>2\pi c\lambda |v|.
\]
Its boundary has measure zero by integration in \(v\),
apart from a finite set of \(\lambda\)-breakpoints
which also has measure zero. Thus (12) applies, by
squeezing the threshold. Restore the small \(v\)
and \(\lambda\) ranges using (11) and (7).
Integrating in \(v\) gives length
\(K|J|/(\pi c\lambda)\). Accounting for both
center types gives the first line of (2) for
\(\mathcal P\). The uniform error to \(\widehat S\)
is \(o(N^t)\), so the same equivalent holds there.

For (3), the same argument as (11), without the
small-\(\lambda\) restriction, gives
\[
       D_S(y)\ll N^{\rho_S-7/8}/y\qquad (y\ge N^t).
\]
For \(0<p<1\), integrate the distribution above
\(y_0=N^t\):
\[
 I_S(p,t)=y_0^p D_S(y_0)+p\int_{y_0}^\infty y^{p-1}D_S(y)\,dy .
\]
Dominated convergence with \(y=cN^t\) yields (3).
For \(p=1\) use \(y=N^v\). The normalized integrand
\(N^v D_S(N^v)/N^{\rho_S-7/8}\) stays bounded, tends
to \(A\) for \(t<v<\rho_S\), and is eventually zero
for fixed \(v>\rho_S\) by [F] (Note 72), (3).
Use a fixed upper limit larger than \(\rho_S\).
The boundary term is smaller by a logarithm.
For \(p=0\) use (2) directly.

When \(1<p<2\), [P], (13)–(15), gives the limit
\(C_p\) for the normalized integral of
\(|\mathcal P|^p\) on the packets: the only change
is to use (9) for truncation at large \(|w|\) and at
small \(\lambda\), since
\(\lambda^{1-p}\log^{2p}(3/\lambda)\) is integrable
at zero. The corresponding discrete tail follows
by monotone integral comparison there. The constant
is positive by \(\kappa/2<\lambda<1\).
The \(p\)-mass of the uniform error on the packets
is \(\lesssim N^{3p/2-37/48}\) by their total length,
smaller by a fixed power \(5(p-1)/48\) than the
main scale. Outside the packets the threshold
is not reached. To recover the whole constant
above the threshold, first restrict below to
\(\lambda\ge a,\ |w|\le T\), with fixed \(a,T\).
The part at or below \(N^t\) there is
\(O_T(N^{pt-7/8})\), negligible. Let \(T\) grow
and \(a\) shrink. This finishes (3), using [P] for
the remaining orders.

## 4. A quadratic estimate away from a mixed center

We turn to the mixed choice \(M\). The height estimate
alone in [C] (Note 75) does not give the measure in (2).
For a denominator \(q\le N^{1/6}\), let
\[
 H_{q,n}=H^{01}_{q,n}(w^*),\qquad
 \mathscr H_q(\delta)=\sum_{n=N}^{2N}H_{q,n}e(n\delta)
\]
in [F], (5), with the weights of (1). These sums use
all integer \(n\). By [F], (4)–(6), up to
\(\lesssim N^{3/2}\), \(\widehat M\) is the half-sum
obtained as follows. At each of \(\xi,\xi+1/2\)
use \(\mathscr H_q\) with the displacement from
the unique reduced center of denominator
\(q\le N^{1/6}\) within \(1/(q N^{5/6})\), or zero
if none exists. If \(q\) is not squarefree, or
\(q>\kappa U_*\), the contribution fits the error by
[C], Section 1: the mean in [P], (7), is zero in
both cases, so one uses the discrepancy there on
the von Mangoldt side.

We prove for squarefree \(q\le\kappa U_*\) that
\[
 \int_{B/N\le|\delta|\le1/2}|\mathscr H_q(\delta)|^2\,d\delta
                    \lesssim {N^{2\rho_M-1}\over B}
                 \qquad (1\le B\le N^{1/8}).                     \tag{13}
\]
Here \(B\) now denotes a real scale, not the prime set
of (5). In particular, take \(B=N^{\rho_M-t}\).
On each packet the central interval has length
\(O(B/N)\), and the same upper power for the
superlevel measure on the complement follows from
(13) by Chebyshev. Sum over the \(O(N^{2u})\) centers
on the two translates. This will give the upper
bound for \(M\) in (2).

**The coefficient before dropping prime factors.**
Write \(U=n^u,\ k=U/q,\ Y=(\log n)/24\) and
\[
 \begin{split}
 W(x)&=(x-h_n)_++(Y-x-h_n)_+\qquad(0\le x\le Y),\\
 C_q&=\tfrac12\big(\log n+\log(q/\gamma_n)-\log(2\pi)
                      -1-\gamma_E\big)-\log F_n+\gamma_E,\\
 m_b(y)&=\sum_{\substack{j\le y\\(j,b)=1}}\mu(j)/j,\qquad
 E_b(v)=\exp(v/2)m_b(\exp v),
 \end{split}
\]
with \(\gamma_E\) Euler's constant. For integer \(b\),
these are the functions of [C], Section 2. We claim
\[
 \begin{split}
 H_{q,n}
 &= {4\mu(q)\over \pi^2\gamma_n U\sqrt{D_0}}
      \sum_{f\mid q}\mu(q/f) B_f(n)
                 E_q(\log k) E_q(\log(k f))\\
 &\qquad +O_\epsilon(N^{23/48+\epsilon}),
 \end{split}                                                       \tag{14}
\]
\[
 \sup_n|B_f(n)|+\operatorname{Var}_n B_f\lesssim1.                 \tag{15}
\]
Variation is on the integer target interval at fixed
\(q,f\). In particular the error is smaller by more
than \(1/16\) in power than \(N^{\rho_M-1}\).

Here are the details of this extension of [C].
In the variable \(x=\log(D(a)/D_0)\) write
\(D=D_0\exp x,\ a=F_n/D^2,\ z=C_q+\log F_n-\gamma_E\).
As in [C], (15), define for \(f\mid q\)
\[
 G_f=-\sum_{j\le D}{\mu(j)(f,j)\over j}(z-\log a-\log j)
       +\sum_{j,s\le D}{\mu(j)\Lambda(s)\over js}(f,js),\qquad
 B_f(n)=\sqrt{D_0/f}\int_0^Y W(x)(G_f+{\bf1}_{f=1})\,dx .
                                                                    \tag{16}
\]
The \(f\) in (16) is not subject to any bound on its
number of prime factors. With the change of variable
\(y=\log D\), \(G_f\) depends on \(n\) only through
\(C_q\), since \(z-\log a=C_q+2y-\gamma_E\).
On the union of the integration ranges, for
\(|C_q|\ll L\), we have
\[
       |G_f+{\bf1}_{f=1}|+|\partial_{C_q}G_f|
                              \lesssim\sqrt{f/\exp y}.            \tag{17}
\]
Indeed use [C], (18), **not** its large-prime
approximation (17). The exact formula there follows
for every squarefree \(f\) by expanding the gcd as
a sum of totients. For \(r\mid f,\ D\gg N^d\),
\[
 |m_r(D/r)|+\left|\int_{D/r}^\infty m_r(v){dv\over v}\right|
                                   \lesssim\sqrt{r/D}
\]
by [F], (19)–(21), or the reciprocal Euler product
as in [C]. Here \(D/r\gg N^{d-u}\), and the
product \(\prod_{\ell\mid r}(1-\ell^{-1/2-\epsilon})^{-1}\)
over primes is \(\lesssim1\) by the divisor bound.
Thus the first sum of [C], (18), its derivative,
and its harmonic prime-power error satisfy (17).
In its correction at each prime \(\ell\mid f\)
the factor \(\sum_{\ell^j\le D,j\ge1}\log(\ell)/\ell^j\)
is \(O(\log(\ell)/\ell)\), which pays for the
factor \(\ell\) there. Summing over divisors or
prime factors costs only \(N^{o(1)}\).
This proves (17).

Both \(\log D_0\) and \(C_q\) have bounded variation
by the monotone factors of (1). Also \(D_0\asymp N^d\).
After changing variables to \(y\), the varying
integration weight is the translate of \(W\)
extended by zero. Its \(L^1\) variation under each
unit of change in \(\log D_0,Y,h_n\) is \(O(L)\),
by its piecewise linear formula and the two endpoints.
Now (17) proves (15), including the moving shifts
and floors, without differentiating any arithmetic
cutoff inside \(G_f\).

The proofs of [C], (14) and (16), work for every
squarefree \(q\le\kappa U_*\): the endpoint
argument uses only [F], (14)–(17), and the averaging
uses just a discrepancy of one for multiples and
the Ramanujan formula of [P], (7). More precisely,
the two averages in [C], (16), each have error
\(\lesssim q U N^{-1/4}\), retaining \(q\) before
using its maximum. The first mean per unit \(x\)
is \(-2\mu(q)m_q(k)\). The second is twice
\[
 -\sum_{m\le U}{\mu(m)(q,m)\over m}
                  (G_{q/(q,m)}+{\bf1}_{q\mid m})
   =-\sum_{f\mid q}\mu(q/f)m_q(k f)(G_f+{\bf1}_{f=1}).
\]
This time group by \(m=(q/f)j,\ (j,q)=1\) for
nonzero terms. The normalized absolute masses on
the two labels are \(\lesssim1\) by [V] (Note 74),
(8), and the corresponding continuous bounds follow
from (17) and the divisor bound. Use the two averages
on successive fibers of the separated region,
each a union of at most two intervals. The other
allowed length at \(x\) is \(W(x)\).
The resulting discrepancy in \(H_{q,n}\) is
\(\lesssim N^{2/3}q^{-1} q U N^{-1/4}=N^{23/48}\)
up to the allowed loss. The endpoint error in
[C], (14), also fits. Using
\(m_q(k)m_q(k f)=E_q(\log k)E_q(\log(k f))/(k\sqrt f)\)
now gives (14).

**Sampling the signal.** We need the following
extension of [C], (7):
\[
 \int_{-L}^{L}\sup_{|w|\le l}|E_q(v+w)-E_q(v)|^2\,dv
                    \lesssim l\qquad (N^{-1}\le l\le1).          \tag{18}
\]
By [C], (6), the Laplace transform is
\[
 {1\over(s-1/2)\zeta(s+1/2)}
      \prod_{\ell\mid q,\ \ell\ {\rm prime}}
               (1-\ell^{-s-1/2})^{-1}.
\]
For each fixed \(0<\sigma<1/4\) on \(\Re s=\sigma\)
it is \(\ll_{\sigma,\epsilon} N^\epsilon
(1+|\Im s|)^{-1+\epsilon}\) by [D] at conductor one
and the finite Euler product. Thus for a fixed
shift \(|w|\le1\), the integrated square on
\([-L-2,L+2]\) is
\[
 \ll_{\sigma,\epsilon} N^{2\sigma+2\epsilon}
   \int_{\mathbb R}{\min(1,w^2(1+|\tau|)^2)\over
                (1+|\tau|)^{2-2\epsilon}}\,d\tau
 \ll_{\sigma,\epsilon} N^{2\sigma+2\epsilon}|w|^{1-2\epsilon}
\]
by damped Plancherel, for \(0<\epsilon<1/4\).
Chain the shifts as in [C] on meshes \(l2^{-j}\)
down to a step between \(N^{-4}/2\) and \(N^{-4}\).
The sum of integrated squares over \(O(2^j)\)
edges at each level is \(\lesssim l\), taking
\(\sigma,\epsilon\) arbitrarily small, and Cauchy
over the levels costs only logs. For the final mesh
one cannot just bound the largest jump pointwise.
However a remaining displacement of this size
from any mesh point can only see a jump within
the entire interval \([v-2l,v+2l]\). Each final
step crosses at most one jump, by logarithmic
spacing. Bound its square by the sum of \(1/j\)
over all \(j\) with \(\log j\) in that interval.
Integrating in \(v\) costs \(O(l L)\). The smooth
factor varies by \(\lesssim N^{-4}\) on a step
since \(\sup_{|v|\le L+3}|E_q(v)|\lesssim1\)
by [F] or convolution. This proves (18).

For integer \(1\le m\le N\) and \(r\mid q\), let
\(T_r(x)=u\log x+\log(r/q)\). For
\(N\le n\le 2N-m\), and \(n\le x\le n+1\),
\(T_r(n),T_r(n+m)\) are both within \(m/N\)
of \(T_r(x)\). Since \(T_r'(x)\asymp1/N\)
and the relevant range is inside \([-L,L]\),
(18) gives
\[
 \sum_{n=N}^{2N-m}|E_q(T_r(n+m))-E_q(T_r(n))|^2\lesssim m .
\]
Use this for \(r=1,f\) in (14).
The coefficient \(1/(\gamma_n U\sqrt{D_0})\)
has supremum plus variation \(\ll N^{\rho_M-1}\).
For the variation factors, the sum of absolute
increments over shifts by \(m\) costs at most
\(m\) times total variation. Use (15), the supremum
bounds, and the divisor bound. For the main part
\(H^0_{q,n}\) of (14), extended by zero, we obtain
\[
       \sum_{n\in\mathbb Z}|H^0_{q,n+m}-H^0_{q,n}|^2
                              \lesssim m N^{2\rho_M-2}.
\]
For \(B\ge 2\) average Parseval for these
increments over \(1\le m\le\lceil2N/B\rceil\).
On \(B/N\le|\delta|\le1/2\) the mean of
\(|e(m\delta)-1|^2\) is bounded below by a positive
constant by geometric summation. This yields
(13) for the main part. Use ordinary Parseval and
the supremum bound for \(B<2\). The error of (14)
has total squared mass \(\lesssim N^{1+23/24}\),
which fits even at \(B=N^{1/8}\). This proves (13).

## 5. Detecting a mixed jump at a moving target

We now prove the matching power for the mixed
superlevel measure. A short average as in [C], (20),
does not by itself show that the response is spread
across the wider range of frequencies needed here.
We recenter the test at a different real target
for each denominator.

Fix \(3/2<t<\rho_M\). Choose
\[
 0<\lambda<\min(10^{-6},(\rho_M-t)/100),\qquad
 h=N^{-20\lambda},\qquad T=N^{\rho_M-t-50\lambda}.
\]
Here \(\lambda\) is a small loss parameter, unrelated
to Section 2. We have \(1/T=o(h)\).
Let \(\psi\ge0\) be smooth of integral one and
compactly supported on \((1,2)\). Put
\[
 g(x)=\psi(x)-\psi(-x),\qquad
 K_a(n)={T\over a}g\big(T(n/a-1)\big).
\]
For \(a\asymp N\), the two halves of \(K_a\)
have masses \(1+O(T/N),-1+O(T/N)\) on integer
\(n\), by Riemann summation. In this section take
\(1.05N\le a\le1.95N\), so all their nonzero
terms have \(N\le n\le2N\).

**Jump claim.** At least \(N^{u-45\lambda}\) different
odd denominators \(N^{u-5\lambda}\le P\le \kappa U_*/2\),
each a prime or a product of two distinct primes
above \(N^{1/40}\), have some real \(a\) as above
with
\[
       \left|\sum_n K_a(n)(H_{P,n}+H_{2P,n})\right|
                         > N^{\rho_M-1-6\lambda}.                \tag{19}
\]

To prove it, use the following notation and
estimates from [C], Sections 2–3. Write
\[
 \begin{split}
 \mathcal H(P,n)&={\pi^2\gamma_n U\sqrt{D_0}\over4}
                                  (H_{P,n}+H_{2P,n}),\\
 \tau_\nu(y)&=\mu(\nu)\sqrt y\,m_\nu(y/\nu),\\
 a_{\nu,b}(y)&=b\sqrt y\sum_{\substack{j\le y\\(j,\nu)=b}}\mu(j)/j
                  \qquad(\nu=1,2,\ b\mid\nu).
 \end{split}
\]
The functions \(a_{\nu,b}\) are fixed multiples
of \(E_1\) or \(E_2\) at \(\log y\) or \(\log(y/2)\).
For \(k_P=U/P\), [C], (13), gives
\[
 \mathcal H(P,n)
  =\sum_{\nu=1,2}{\tau_\nu(k_P)\over\nu}
       \sum_{f\mid P}\sum_{b\mid\nu} a_{\nu,b}(k_P f)\,
          \mathcal B_{\nu/b}(\log(D_0/f),C_{\nu P})
                             +O(N^{-1/300}).                     \tag{20}
\]
The functions \(\mathcal B_i\) of [C], (12), have
supremum and Lipschitz bounds \(\lesssim1\) in
both arguments and \(\log n\) in the ranges used
here. In particular
\[
 \begin{split}
 \mathcal B_1(s,C)&=-C B(s)+B^*(s),\\
 B(s)&=\int_0^Y W(x)\exp(-x/2)E_1(s+x)\,dx,\\
 B^*(s)&=\int_0^\infty \exp(-x/2)B(s+x)\,dx .
 \end{split}
\]
The arguments \(\log(D_0/f)\) are in
\([L/100,L/5]\). The same supremum and Lipschitz
bounds hold for \(B,B^*\).

Choose an integer \(n_0\in[1.1N,1.9N]\) a fixed
positive fraction of \(N\) away from all jumps of
\(\lfloor\log_2(n+2)\rfloor\), such that
\(U_0=n_0^u\) has the following property:
for \(b=1,2\) and \(c=0,-\log2\), the change of
\(E_b(\log U_0+c)\) under every shift of size
at most \(100h\) is at most \(N^{-5\lambda}\).
Indeed the log intervals remaining away from the
jumps have total length bounded below. Apply (18)
with \(q=1,2\), shift radius \(200h\) and half
the tolerance. This excludes length
\(\lesssim N^{-10\lambda}\), since the derivative
in \(\log n\) is \(u\) for the argument. Rounding
to the nearest integer is then harmless, keeping
an interior margin. This extra choice will control
the \(f=P\) term at different target centers.

Set \(D_{00}=\sqrt{F_{n_0}/n_0^{1/3}}\). Write
\(C(v)\) for \(C_q\) at \(n=n_0,\ q=\exp v\),
and put
\[
 \begin{split}
 J&=[(u/2-2\lambda)\log N,(u/2-\lambda)\log N],\\
 r(x)&=\log U_0-x,\qquad s(x)=\log D_{00}-x,\qquad
 A_1(x)=E_1(r(x)).
 \end{split}
\]
As in [C], (22), call \(x\) coarse good if each
\(E_b(r(x)+c)\) for the same \(b,c\) changes
by at most \(N^{-\lambda/8}\) under all shifts
of size at most \(100N^{-\lambda}\); call it
fine good using \(N^{-5\lambda}\) and \(100h\)
instead. The excluded lengths on \(J\) enlarged
by one unit at each end are respectively
\[
                   \lesssim N^{-3\lambda/4},
                   \qquad\lesssim N^{-10\lambda}.                \tag{21}
\]
Again use (18). The two goodness tests are
separate, with no requirement that the same point
pass both.

Suppose fewer denominators than claimed satisfy
(19). For each coarse good \(x,y\in J\), comparison
of a prime and a semiprime will force
\[
 \left|A_1(x)\mathcal B_1(s(y),C(x+y))+
       A_1(y)\mathcal B_1(s(x),C(x+y))\right|
                               \lesssim N^{-\lambda/8},          \tag{22}
\]
where the functions use \(n_0\). We detail how the
two moving tests replace the common intervals of [C].

Put \(k_0=U_0\exp(-x-y)\), between \(N^{2\lambda}\)
and \(2N^{4\lambda}\). Choose an odd squarefree \(j\)
within \(20\sqrt{k_0}\) of \(k_0\) by the elementary
squarefree count in [C], Section 4. Choose fine
good \(x',y'\) with
\[
      x'+y'=\log(U_0/j),\quad
      |x'-x|\le N^{-4\lambda},\quad |y'-y|\le30N^{-\lambda}.
\]
Use (21) on an interval of length \(2N^{-4\lambda}\)
and its reflection. Take distinct primes \(p_1,p_2\)
in log intervals \([x',x'+h],[y',y'+h]\) and a
prime \(P'\) in the log interval
\([x'+y',x'+y'+h]\). We can arrange that \(P=p_1p_2\)
and \(P'\) both fail (19) for every allowed center.
Indeed the RH prime number theorem gives
\(\gg N^{u-44\lambda}/L^2\) distinct products,
deleting coincidences and allowing two orders,
and \(\gg N^{u-24\lambda}/L\) primes as in [C].
All satisfy the required size ranges; in particular
\(P,P'\le N^{u-2\lambda}\exp(O(N^{-\lambda}))<\kappa U_*/2\)
for large \(N\). Our contrary assumption costs fewer than \(N^{u-45\lambda}\)
choices.

Take
\[
          a_P=(jP)^{16},\qquad a_{P'}=(jP')^{16}.
\]
They are in fact integers; no common target is
required. Both logarithms differ from \(\log n_0\)
by at most \(32h\), and on the support of either
test the corresponding \(\log n\) differs from
\(\log n_0\) by at most \(33h\). In particular both
centers are allowed. The multiplier of the sum
of \(H\)'s in \(\mathcal H\) is
\(\asymp L^2 N^{1-\rho_M}\) and changes relatively
by \(O(h)\) on this range, since the log floor is
fixed and the errors from the other floors are
\(o(h)\). The failure of (19) and [C], (4), give
\[
   \left|\sum_n K_{a_P}(n)\mathcal H(P,n)\right|
                              \lesssim N^{-6\lambda}             \tag{23}
\]
and likewise with \(P'\).

On the positive or negative side of its own test,
\(k_P=j(n/a_P)^u\) is strictly above or below \(j\),
respectively, within \(O(j/T)=o(1)\). The same
holds for \(P'\). Thus \(\tau_\nu(k_P)\) and
\(a_{\nu,b}(k_P)\) can be replaced by their
corresponding one-sided limits at \(j\) at cost
\(\lesssim1/T\); on either side only the square-root
factor changes. In (20) freeze the arguments of
the \(\mathcal B_i\) at \(n_0\) and use
\(C(x'+y'+\log\nu)\) for \(C_{\nu P},C_{\nu P'}\),
at cost \(\lesssim h\). Replace \(\log P,\log P'\)
by \(x'+y'\) and the separate \(\log p_1,\log p_2\)
by \(x',y'\) in those arguments at the same cost.

Compare the two expressions (20) on the same
side of their respective tests. The \(f=1\) terms
now agree up to \(\lesssim h\). For \(f=P,P'\)
the argument \(k_P P\) or \(k_{P'}P'\) is \(U\)
at the separate targets. The choice of \(n_0\)
allows us to freeze \(a_{\nu,b}(U)\) at \(U_0\)
with error \(O(N^{-5\lambda})\). Thus these terms
agree up to \(\lesssim N^{-5\lambda}\).
For the two remaining terms \(f=p_2,p_1\) from
the product denominator, \(k_P f=U/p_1,U/p_2\)
respectively. Use fine goodness at \(x',y'\)
to freeze the arguments of \(a_{\nu,b}\)
at \(\exp r(x'),\exp r(y')\), respectively,
with the same error. All log perturbations here
are at most \(100h\).

After these replacements each expression is constant
on each side of its own test, up to
\(\lesssim N^{-5\lambda}\). Subtracting the prime
expression from the product one gives on side
\(\pm\), up to this error,
\[
 \begin{split}
 &\sum_{\nu=1,2}{\tau_\nu(j^\pm)\over\nu}\,R_\nu,\qquad
 C_\nu'=C(x'+y'+\log\nu),\\
 R_\nu&=\sum_{b\mid\nu}
       \Big[a_{\nu,b}(\exp r(x'))
                  \mathcal B_{\nu/b}(s(y'),C_\nu')\\
 &\hspace{34mm}+
         a_{\nu,b}(\exp r(y'))
                  \mathcal B_{\nu/b}(s(x'),C_\nu')\Big].
 \end{split}
\]
Use (23) and the two signed masses, whose errors
\(O(T/N)\) are negligible. The jump of \(\tau_2\)
at \(j\) is zero since \(j\) is odd, whereas
the jump of \(\tau_1\) has modulus
\(1/\sqrt j\gg N^{-2\lambda}\). This gives
\(|R_1|\lesssim N^{-3\lambda}\). Coarse goodness
and Lipschitz continuity give (22).

To see the contradiction, [C], (9), on the image
\(s(J)\) supplies a point in its middle three quarters
with \(|B|\gg_\lambda L,\ |B^*|\le4|B|\), and
on \(r(J)\) it gives \(\int_{r(J)}|E_1|\gg_\lambda1\).
Move the first point by at most \(N^{-\lambda/2}\)
to \(s(y)\) with \(y\in J\) coarse good by (21).
This changes \(B,B^*\) negligibly.
Since \(C(x+y)\gg L\) throughout \(J^2\)
as in [C], Section 5, we have
\(|\mathcal B_1(s(y),C(x+y))|\gg_\lambda L^2\).
Apply (22) with \(x=y\) to show that
\(|A_1(y)|\lesssim N^{-\lambda/8}\), then with
arbitrary coarse good \(x\) to get the same bound
on \(A_1(x)\). The remaining set has negligible
integral by (21) and the subpower bound for \(E_1\).
This contradicts the second assertion and proves (19).

## 6. From a jump to the size of a frequency set

For each \(P\) in (19) take its own \(a\), and define
\[
    F(\delta)=\mathscr H_P(\delta)+\mathscr H_{2P}(\delta),\qquad
    K(\delta)=\sum_n K_a(n)e(n\delta).
\]
The symbol \(K(\delta)\) here denotes the test,
not the scalar in (7). We have
\[
 \left|\int_{\mathbb T} F(\delta)\overline{K(\delta)}\,d\delta\right|
                           > N^{\rho_M-1-6\lambda}.              \tag{24}
\]
For \(w=N|\delta|\), \(0\le|\delta|\le1/2\), we have
\[
       |K(\delta)|\ll w/T+T/N,\qquad
       |K(\delta)|\ll_j(1+w/T)^{-j}                              \tag{25}
\]
for each positive integer \(j\). For the first bound
subtract the central phase \(e(a\delta)\), using the
total mass \(O(T/N)\). For the second, take finite
differences \(j\) times in the smooth weight. Its
absolute sum is \(O(1)\), and that of its differences
of order \(j\) is \(O_j((T/N)^j)\).

The absolute integral of \(F\) over every dyadic
block \(R\le w<2R\), \(1\le R\le N^{1/8}\), is
\(\lesssim N^{\rho_M-1}\) by Cauchy and (13).
The same holds for \(w<1\) by [C], (4).
By (25), the ranges \(w<T N^{-10\lambda}\) and
\(T N^{10\lambda}<w\le N^{1/8}\) therefore give
negligible contributions to (24), bounding a
partial block by the same absolute integral and
using the supremum of the test on the part retained.
For \(w>N^{1/8}\), take \(j\) large since
\(T\le N^{65/1024}\), and use the bound
\(\sup |F|\lesssim N^{\rho_M}\). We conclude that
on the band
\[
       \mathcal A=\{\delta:\ T N^{-10\lambda}\le w\le T N^{10\lambda}\}
\]
the absolute integral of \(F\) is
\(\gg N^{\rho_M-1-6\lambda}\). Its part with
\(|F|\le 4cN^t\) costs
\(O_c(N^{\rho_M-1-40\lambda})\).
By (13) again,
\[
     \int_{\mathcal A}|F|^2\lesssim
             N^{2\rho_M-1+10\lambda}/T .
\]
Another Cauchy inequality forces
\[
     \operatorname{meas}\{\delta\in\mathcal A:\ |F(\delta)|>4cN^t\}
                           \ \ge\ T N^{-1-23\lambda}              \tag{26}
\]
for large \(N\), absorbing a power loss smaller
than \(\lambda\). This step converts a signed
test at one location into a count of frequencies.

For every reduced \(l/P\), the approximation
of Section 4 gives
\[
      \widehat M(l/P+\delta)=\tfrac12 F(\delta)
                                    +O_\epsilon(N^{3/2+\epsilon})
                         \qquad(\delta\in\mathcal A).
\]
Indeed \(P\) is odd, the other denominator is \(2P\),
and \(T N^{10\lambda}\le N^{65/1024}\)
is smaller than \(N^{1/6}/(2P)\). Thus the
threshold \(cN^t\) is reached throughout (26).
These bands are disjoint over all centers by rational
spacing. There are at least \(N^{u-45\lambda}\)
denominators, each with \(\gg N^{u-5\lambda}\)
reduced numerators. Hence
\[
        D_M(cN^t)\gg N^{\rho_M-7/8-t-123\lambda}.
\]
Let \(\lambda\) be arbitrarily small. This proves
the mixed assertion of (2).

## 7. The bilateral case and superposition

For \(V\) the upper bound in (2) follows from
[V], Theorem 2, at \(p=2\) with any
\(0<\eta<t-3/2\). We record the lower bound
since it uses a different frequency geometry.
Take
\[
       \theta=\rho_V-t\in(0,35/1536).
\]
Fix \(0<\theta_1<\theta<\theta_2<35/1536\).
By [V], Section 6, take odd squarefree
\(4U_*/5\le b\le9U_*/10\) with
\(\sum_{\ell\mid b,\ \ell\ {\rm prime}}\ell^{-1/4}
\le\epsilon_0\) for a sufficiently small fixed
\(\epsilon_0>0\) depending on the two endpoints.
There are \(\gg U_*\) choices. For every prime
\[
        N^{d+\theta_1}\le r\le N^{d+\theta_2}
\]
and \(P=br\), the negative bound in [V], (20),
and the real part in [V], (5), give
\[
     |\widehat V(l/P+\delta)|\ge c_1 N^{5/3}/P
     \qquad ((l,P)=1,\ |\delta|\le1/(20N))
\]
with \(c_1>0\) independent of the choices.
The error is smaller by a fixed power. Now take
\(r\in[c_2 N^{d+\theta},2c_2 N^{d+\theta}]\)
with \(c_2>0\) sufficiently small in terms of
\(c,c_1\). These centers exceed the required threshold
on the indicated intervals, since \(u+d+\theta=5/3-t\).
By the prime number theorem there are
\(\gg N^{5/3-t}/L\) distinct denominators:
\(r\) is the unique largest prime factor.
Each has \(\gg N^{5/3-t}\) reduced numerators,
and the intervals are disjoint. This gives
\[
                  D_V(cN^t)\gg N^{7/3-2t}/L,
\]
as required for (2).

For (4), at each fixed height exponent \(v>3/2\)
away from the three supremum exponents the active
measure powers are distinct. In fact
\(b_S-b_M=\rho_S-\rho_M>0\), while
\(b_V-b_S=\rho_S-v>0\) whenever \(V\) is active.
Take the index with largest measure power among
the active terms. Its contribution above \(4N^v\)
in magnitude, including its coefficient, has by
(2) the same measure power as above \(N^v\).
Deleting the sets where any other term has
magnitude \(>N^v\) costs a smaller power; the
inactive terms have smaller supremum power by [F].
Together with the union upper bound this proves
the asserted power for the measure of the combination.
It also applies to the original \(t\) if only a
zero coefficient has supremum power \(t\).

For any \(v>t\) outside the excluded finite set
we thus get a lower bound on the integral in (4)
by multiplying this measure by \(N^{pv}\).
Approximation from the interior of each interval
\([t,\rho_X]\) proves the desired lower power.
For an upper bound, use a largest summand in
absolute value. It must exceed \(N^t/3\), and the
integrand is at most \(3^p\) times its \(p\)-th
power. For each active summand partition by a fixed
mesh in height exponent from \(t\) to just below
its supremum power. Apply (2) at each lower endpoint,
allowing the factor \(1/3\); on the last part use
the supremum bound of [F]. Let the mesh tend to
zero. This proves (4).

## 8. Inputs and distinctions

* [D] is the external primitive Dirichlet critical-line
  theorem, including conductor one, in OpenAI family
  384, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  We cite that input, not a local rebuild.
* [F] Note 72, SHA-256
  05427dd1be7090bb0f5b0083afe145f5078476ca35ea07067d95537dc6d289f9,
  supplies the uniform single-rational comparison.
  [P] Note 73, SHA-256
  ce97619d38166291356ca28aef0c2a300b0183cf0cbe47230e4439b8092a5258,
  supplies (8), the prime-set average and (3) for
  \(p\ge2\).
* [V] Note 74, SHA-256
  3139944f0bfa006a7e059ed9b6222bea4bce678a5c52b733d6493829e24a5654,
  supplies the sign and count on the bilateral packets.
  [C] Note 75, SHA-256
  58dfa30b46302a793dace9e177507738cec4b7bf2b11e42d284dfed8d844559f,
  supplies the mixed decomposition and jump argument.
  The conclusion on \(V\) is a direct localization
  of [V]. For \(M\), unlike the moment argument in
  [C], it is necessary here to show enough width at
  intermediate heights; (13) and the moving test (19)
  do this.
* For ordinary Goldbach Fourier or squared estimates
  compare A. D. Droll, Hexagon 2611.01394v1, Lemma 3.2,
  and T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang,
  Hexagon 2612.01454v1, Theorem 1.1. For the weighted
  Möbius signal compare A. Akbary, N. Ng and M. Shahabi,
  arXiv:1306.1657, Corollary 1.6 and Section 4.
  None of the assertions here requires a negative
  moment hypothesis on zeta derivatives.

The variable in (2) is dual to the even targets of
(1). We do not count exceptions to ordinary Goldbach
or control the signed residual separately at every
target.

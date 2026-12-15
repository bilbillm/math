# The large Fourier values of the complete separated B22 sum

**Research note 73.** 15 December 2026 UTC. AI-assisted paper draft.

We obtain a lower bound of order \(N^{7/3}\) on
the squared sum over even targets in the original
separated von Mangoldt integral. There is no further
choice of short labels or gcd classes. We evaluate
the leading constant for the energy above a range
of Fourier thresholds, and obtain asymptotics for
the entire Fourier \(p\)-moment for every fixed
\(p>12/5\). We use the external Dirichlet critical-line
theorem [D] through earlier estimates. We do not
claim an asymptotic for the full second moment or a
pointwise solution.

## 1. The sequence and its Fourier moments

Let \(N\le n\le2N\) be integers, \(e(x)=\exp(2\pi i x)\),
and let \(\mathbb T\) have mass one. Put
\[
 Q_n=\lfloor n^{1/3}\rfloor,\quad
 U_n=\lfloor n^{1/16}\rfloor,\quad
 \gamma_n=256 Q_n\lfloor\log_2(n+2)\rfloor^2/n,\quad
 \alpha_n(a)=-\sum_{d\mid a,\ d\le U_n}\mu(d).
\]
Remove the union \(W_n\) of arcs of radius \(\gamma_n/q\)
at all reduced fractions of denominator \(q\le Q_n\).
Use **every** ordered pair
\[
  n^{1/4}<a,b\le Q_n,\qquad
       |\log(b/a)|>(1+\log n)^{3/50}.
\]
With the sum over exactly these pairs put
\[
 \begin{split}
 S(n)&=\sum_{a,b}\alpha_n(a)\alpha_n(b)
   \int_{\mathbb T\setminus W_n} e(-n\theta)
   \sum_{U_n<k\le n/a}\Lambda(k)e(ak\theta)
   \sum_{U_n<l\le n/b}\Lambda(l)e(bl\theta)\,d\theta,\\
 \mathcal S_N(\xi)&=\sum_{\substack{N\le n\le2N\\2\mid n}}
                                       S(n)e(n\xi).
 \end{split}                                                       \tag{1}
\]
Thus this is \(00\) with the original short coefficients
of [F] (Note 72), including the zero offset.
No extra clipping, marking, gcd or label selection
is imposed. The sequence is real by reflection.
Write \(\lesssim\) for a bound allowing a factor
\(O_\epsilon(N^\epsilon)\) for every fixed
\(\epsilon>0\). All constants below are positive
and finite when so stated, with no power losses in
asymptotic equivalents.

**Theorem 1.** Use [D]. Set
\(\rho=77/48\). For every fixed \(p\ge2\) there is
a constant \(C_p\in(0,\infty)\), given in (6)
below, such that for each fixed \(0<\eta<5/48\),
\[
 \int_{|\mathcal S_N(\xi)|>N^{3/2+\eta}}
                   |\mathcal S_N(\xi)|^p\,d\xi
                   \sim C_p N^{p\rho-7/8}.                     \tag{2}
\]
For every fixed \(p>12/5\),
\[
        \int_{\mathbb T}|\mathcal S_N(\xi)|^p\,d\xi
                     \sim C_p N^{p\rho-7/8}.                    \tag{3}
\]
In particular
\[
 \begin{split}
  \liminf_{N\to\infty} N^{-7/3}
         \sum_{\substack{N\le n\le2N\\2\mid n}} S(n)^2
                   &\ge C_2>0,\\
  N^\rho &\ll \sup_\xi|\mathcal S_N(\xi)|
                              \lesssim N^\rho .
 \end{split}                                                       \tag{4}
\]
At \(p=4\), (3) says that the sum of
\(S(n_1)S(n_2)S(n_3)S(n_4)\) over even targets
in the interval with \(n_1+n_2=n_3+n_4\) is
asymptotic to \(C_4 N^{133/24}\). It is **not**
a fourth moment of the individual \(S(n)\).

The upper bound available here for the first sum in
(4) before normalization is still [S] (Note 64r1),
(4), of power \(19/8\). The power gap is \(1/24\).
The lower bound in (4) follows from (2) by Parseval;
the supremum will also be clear directly. We give no
such lower bound for the bilateral Vaughan choice.

Here is the constant. Let
\[
 V=N^{1/16},\quad \kappa=2^{1/16},\qquad
 K={(\log 2)^2\over 2\pi^2\cdot 256\cdot144},
 \qquad c_*={1\over2}\prod_{\ell>2}
                 (1-2/\ell^2+1/\ell^3)
\]
with product over odd primes. Form a random set
\(B\) of odd primes by independent inclusion with
probabilities \((\ell-1)/(\ell^2+\ell-1)\).
For a set \(B'\) of primes define
\[
 \begin{split}
 m_{B'}(y)&=\sum_{\substack{d\le y\\
                 \ell\nmid d\ \forall\ell\in B'}}{\mu(d)\over d},\\
 b_B(\lambda,x)&=m_B(x^{1/16}/\lambda)^2
          +\tfrac12 m_{B\cup\{2\}}(x^{1/16}/(2\lambda))^2,\\
 G_B(\lambda,u)&=\int_1^2 x^{2/3} b_B(\lambda,x)e(ux)\,dx .
 \end{split}                                                       \tag{5}
\]
Empty sums are zero. For each \(\lambda>0\) only finitely
many primes enter this definition. Then
\[
        C_p=2 c_* K^p\int_0^\kappa \lambda^{1-p}
             \mathbb E\int_{\mathbb R}|G_B(\lambda,u)|^p
                                            \,du\,d\lambda .     \tag{6}
\]
For instance, by restricting (6) to
\(\kappa/2<\lambda<1\) where \(b_B=1\), Plancherel
gives
\[
             C_2\ \ge\ 2 c_* K^2\log(2/\kappa)
                                      \int_1^2 x^{4/3}\,dx .
\]

## 2. Evaluating the rational term

Use
\[
 A_n=\big(\tfrac1{12}\log n-(1+\log n)^{3/50}\big)^2,\qquad
 m_q[n]=\sum_{\substack{d\le U_n\\q\mid d}}{\mu(d)\over d}.
\]
For large \(N\), \(A_n\) is the area of the selected
region in log coordinates. We use the continuous label
interval \((n^{1/4},n^{1/3}]\), which contains precisely
the permitted integers before the ratio test.
For \(q\le N^{1/6}\) let
\(h_q(a)=\mu(q/(q,a))/\varphi(q/(q,a))\), with
parentheses denoting gcd. Uniformly on log subintervals
\(J\) of the label interval one has
\[
       \sum_{\log a\in J}{\alpha_n(a)h_q(a)\over a}
        =-m_q[n]|J|+O_\epsilon(N^{-3/16+\epsilon}).               \tag{7}
\]
Indeed \(h_q(a)=c_q(a)/\varphi(q)\), where
\(c_q(a)=\sum_{r\mid(q,a)}r\mu(q/r)\). For \(d\mid a\)
write \(a=dk\). The sequence \(h_q(dk)\) in \(k\) has
mean \({\bf1}_{q\mid d}\) by the reduced additive
expansion of \(c_q\), and interval discrepancy
\(O(\sum_{r\mid q}r/\varphi(q))\lesssim1\) by the
divisor formula. Partial summation with \(1/(dk)\)
costs an error \(\lesssim n^{-1/4}\) per \(d\),
including the endpoint convention. Summing up to
\(U_n\) proves (7).

The total absolute mass in (7) is \(\lesssim1/q\)
by [F], (11) and the divisor bound, and
\(|m_q[n]|\ll (1+\log N)/q\). Applying (7) on the
fibers of the separated region yields
\[
 \sum_{a,b}{\alpha_n(a)\alpha_n(b)h_q(a)h_q(b)\over ab}
       =m_q[n]^2 A_n+O_\epsilon(N^{-3/16+\epsilon}/q).           \tag{8}
\]
Indeed each fiber consists of at most two intervals;
its log length as a function of the other coordinate
is piecewise linear with variation \(O(\log N)\).

For the geometric sum we use
\[
  \int_{\gamma_n/q<|\beta|\le1/2}e(-n\beta)
           \left(\sum_{m=1}^n e(m\beta)\right)^2\,d\beta
             ={q\over\pi^2\gamma_n}
                  +O\left(1+{q^2\over n\gamma_n^2}\right).
\]
This is Note 71, (15), or follows directly by replacing
\(\cos(2\pi\beta)/\sin^2(\pi\beta)\) by
\(1/(\pi\beta)^2+O(1)\) in the real integrand times
\(\sin^2(\pi n\beta)\), then integrating the oscillating
part by parts. With (8), this gives for [F], (5),
\[
        H^{00}_{q,n}(w^*)
          ={q A_n\over\pi^2\gamma_n}m_q[n]^2
                            +O_\epsilon(N^{23/48+\epsilon}).     \tag{9}
\]
The geometric error here costs only \(\lesssim N^{1/3}\),
using the absolute two-label bound \(\lesssim1/q^2\).

## 3. The even Fourier sum

For each odd squarefree \(1\le q\le\kappa V\), take
the following intervals on the circle:
\[
   \xi={t\over q}+{\nu\over2}+\delta,\qquad
       (t,q)=1,\quad t\bmod q,\quad
       \nu=0,1,\quad |\delta|\le {1\over 2q N^{5/6}} .           \tag{10}
\]
Their union is denoted by \(\mathfrak R\).
The two center types have reduced denominators \(q,2q\),
respectively. These intervals are disjoint for all
large \(N\) by rational spacing. Define \(\mathcal P_N\)
to be zero off them, and on each put
\[
  \mathcal P_N(\xi)={q\over 2\pi^2}
     \sum_{n=N}^{2N} e(n\delta){A_n\over\gamma_n}
                      \big(m_q[n]^2+2m_{2q}[n]^2\big).            \tag{11}
\]
This last sum is over **all** integers in the interval.

We claim the uniform estimate
\[
                   |\mathcal S_N-\mathcal P_N|\lesssim N^{3/2}.
                                                                    \tag{12}
\]
Indeed (1) is obtained by averaging the two transforms
of [F] for \(00\), (2), at \(\xi,\xi+1/2\).
Inside (10) each frequency uses its own rational
center in [F], (4)–(6). Apply (9); the combined errors
there cost \(\lesssim N^{1+23/48}\), which suffices.
This gives (11) with the factor **two** on the second
square from the denominator in (9). Conversely, any
possible main term must have squarefree denominator
at most \(\kappa V\) since otherwise \(m_q[n]=0\).
A term with even squarefree denominator \(2q\)
has exactly the width in (10), with the two centers
interchanged if needed. For an odd denominator \(q\)
the additional annulus of [F], (4), outside (10)
costs \(\lesssim N^{3/2}\) by [F], (6), second line.
This proves (12).

For any odd squarefree \(q\) strictly between
\(\kappa V/2\) and \(V\), we have
\(m_q[n]=\mu(q)/q,\ m_{2q}[n]=0\) on the whole
interval. There exist such \(q\) for all large \(N\),
even primes suffice. At \(\xi=1/q\), (11) is then
of order \(N^{5/3}/V=N^\rho\). This proves the
lower supremum in (4), and [F], (3), gives the
upper one.

## 4. Counting the packets

For \(q\) as in (10), put \(\lambda=q/V\), let
\(B(q)\) be its set of prime divisors, and set
\[
 \begin{split}
 w_{N,n}&={A_n\over 2\pi^2 K\gamma_n N^{2/3}},\\
 G_{N,q}(u)&={1\over N}\sum_{n=N}^{2N}
                 w_{N,n} b_{B(q)}(\lambda,n/N)e(nu/N).
 \end{split}
\]
We have \(w_{N,n}=(n/N)^{2/3}+o(1)\) uniformly from
the explicit floors, and its supremum plus total
variation is bounded by an absolute constant.
For the latter, the numerator, \(n\) and each factor
of the denominator after substituting \(\gamma_n\)
are monotone and comparable to their values at \(N\).
Since \(q\) is squarefree,
\[
       m_q[n]={\mu(q)\over q}m_{B(q)}(n^{1/16}/q),
\]
and similarly with \(2q\). This accounts for the
one-half in (5), after the factor two in (11).
On (10) put \(u=N\delta\),
\(R_{N,q}=N^{1/6}/(2q)\); then
\[
     \mathcal P_N(\xi)={K N^\rho\over\lambda}G_{N,q}(u).
\]
Consequently
\[
 { \displaystyle\int_{\mathfrak R}|\mathcal P_N|^p
        \over N^{p\rho-7/8}}
    ={2K^p\over V^2}
       \sum_{\substack{q\le\kappa V\\q\ {\rm odd,\ squarefree}}}
              \varphi(q)\lambda^{-p}
                     \int_{-R_{N,q}}^{R_{N,q}}|G_{N,q}(u)|^pdu.
                                                                    \tag{13}
\]
Indeed each denominator has \(2\varphi(q)\) packets
and \(d\xi=du/N\). This is the origin of the
power \(7/8\).

First restrict to \(\lambda\ge a>0,\ |u|\le T\)
for fixed \(a,T\); \(R_{N,q}\to\infty\) uniformly.
Only the finitely many primes up to \(\kappa/a\)
affect (5) here. Also
\[
        G_{N,q}(u)=G_{B(q)}(\lambda,u)+o(1)                        \tag{14}
\]
uniformly, by the Riemann sum on a bounded number
of intervals: the step locations are
\(x=(\lambda d)^{16}\) or \(x=(2\lambda d)^{16}\)
for the finite set of possible \(d\). The limiting
integral for each prime pattern is continuous in
\(\lambda,u\), by bounded convergence outside
the finitely many step locations. For \(\lambda\ge a\)
we also have
\[
       |G_{N,q}(u)|\ll_a (1+|u|)^{-1}
                   \quad(|u|\le R_{N,q})
\]
by the same finite variation and the geometric sum,
as \(R_{N,q}<N/2\). The analogous continuous bound
follows by integrating by parts. This controls the
large-\(|u|\) tails for this restriction.

For any fixed continuous \(f(\lambda,B)\) on
\([a,\kappa]\) in \(\lambda\), depending on only
finitely many odd prime inclusions in \(B\), we have
\[
 {1\over V}\sum_{aV\le q\le\kappa V}
        g(q) f(q/V,B(q))
       \longrightarrow c_*\int_a^\kappa \mathbb E f(v,B)\,dv,
 \quad
 g(q)={\bf1}_{2\nmid q}\mu(q)^2{\varphi(q)\over q}.                \tag{15}
\]
Indeed truncate the local factors at a fixed prime
bound containing the specified primes. The resulting
function is periodic for each prime pattern. By the
Chinese remainder theorem its average uses parity
factor \(1/2\), and at odd \(\ell\) the two nonzero
masses for valuation zero and one are
\(1-1/\ell\) and \((1/\ell-1/\ell^2)(1-1/\ell)\).
Their sum gives the factor of \(c_*\), and their
normalized ratio for valuation one gives the inclusion
probability. The average error from primes above the
bound \(J\) is \(O(\sum_{\ell>J}\ell^{-2})\) up to a
fixed factor, by counting \(\ell^2\mid q\) or charging
\(1/\ell\) when \(\ell\mid q\). Let \(J\) grow. This
also proves \(c_*>0\). Equations (14) and (15) give
the corresponding restricted integral of (6) as
the limit of (13), using \(f\) with the factor
\(\lambda^{1-p}\).

## 5. The small-denominator tail

For fixed small \(\delta_0>0\), [D] at conductor
one gives
\[
      \left|\sum_{d\le y}{\mu(d)\over d}\right|
                         \ll_{\delta_0} y^{-1/2+\delta_0}
                      \qquad (y\ge1)
\]
by [F], (19)–(21) in the untwisted case. Define
\[
       D(q)=\prod_{\ell\mid 2q}
                         (1-\ell^{-1/2-\delta_0})^{-1},
\]
where \(\ell\) denotes primes. Excluding primes
dividing \(q\) or \(2q\) gives
\[
  |m_{B(q)}(y)|+|m_{B(q)\cup\{2\}}(y)|
               \ll_{\delta_0} D(q)y^{-1/2+\delta_0}.              \tag{16}
\]
Indeed convolve the unrestricted partial sum at
\(y/j\) with \(1/j\) on integers supported on the
excluded primes. The identity follows from the
Euler factors or finite divisor inversion.

For every fixed \(k>0\) we have
\(\sum_{q\le x}D(q)^k\ll_{k,\delta_0} x\).
After the factor at two, expand the product with
nonnegative squarefree divisor coefficients: a prime
contributes \(O_{k,\delta_0}(\ell^{-1/2-\delta_0})\)
beyond one and its divisibility costs \(1/\ell\).
For the random set \(B\) the corresponding product
over \(B\cup\{2\}\) also has finite moments of every
fixed order, since the inclusion probability is
\(O(1/\ell)\). Thus (16) holds with the corresponding
product for almost every pattern, by finite convolution
for each \(y\) and the same bound by the full product.

By (16),
\[
  \sup_{1\le x\le 2}|b_{B(q)}(\lambda,x)|
               \ll_{\delta_0} D(q)^2\lambda^{1-2\delta_0}.
\]
This bounds the supremum of \(G_{N,q}\) up to
a constant, as well as its \(L^2\) norm on any
interval of length \(N\), by the orthogonality
identity
\[
     \int_{-N/2}^{N/2}|G_{N,q}(u)|^2du
       ={1\over N}\sum_{n=N}^{2N}
                    |w_{N,n}b_{B(q)}(\lambda,n/N)|^2 .
\]
Use these two bounds for \(p\ge2\), taking
\(0<\delta_0<1/(2p)\). The small-\(\lambda\)
part of (13) is
\[
   \ll_{p,\delta_0}
       {1\over V^2}\sum_{q<aV}qD(q)^{2p}(q/V)^{-2p\delta_0}
          \ll_{p,\delta_0} a^{2-2p\delta_0}.                     \tag{17}
\]
The identical estimate in the integral (6) follows
by Plancherel on the real line and the random product
bound. This proves that (13) tends to (6), and that
\(C_p\) is finite. Positivity for every such \(p\)
follows already from \(\kappa/2<\lambda<1\) and
\(u\) near zero.

## 6. Moving from the model to the actual sums

The total measure of (10) is
\(O(V N^{-5/6})=O(N^{-37/48})\). By (12),
\[
  \int_{\mathfrak R}|\mathcal S_N-\mathcal P_N|^p
           \lesssim N^{3p/2-37/48}=o(N^{p\rho-7/8})
                        \qquad (p\ge2).
\]
The fixed gap is \(5(p-1)/48\). The triangle inequality
in \(L^p\) therefore transfers (13) and each of its
fixed restrictions \(\lambda\ge a,\ |u|\le T\) to
the actual transform.

Outside (10), (12) precludes the threshold in (2)
for large \(N\). On the fixed restricted packets their
total measure is \(O_T(V^2/N)=O_T(N^{-7/8})\), so
the \(p\)-mass below or at the threshold on those
packets is \(O_T(N^{p(3/2+\eta)-7/8})\), negligible
since \(\eta<5/48\). Taking first the restricted lower
bound and then \(T\to\infty,\ a\downarrow0\), with
the full packet integral as upper bound, proves (2).

Finally [S], (4), and Parseval give
\(\int_{\mathbb T}|\mathcal S_N|^2\lesssim N^{19/8}\).
Off (10), (12) now bounds the \(p\)-mass by
\[
          \lesssim N^{3(p-2)/2+19/8}
                         =o(N^{p\rho-7/8})
                   \qquad (p>12/5).
\]
The power gap is \(5p/48-1/4\). This proves (3).
It does not settle the endpoint \(12/5\).

## 7. Inputs and distinctions

* [F] Note 72, *A single rational term for the Fourier
  sums of the signed B22 residuals*, SHA-256
  05427dd1be7090bb0f5b0083afe145f5078476ca35ea07067d95537dc6d289f9.
  [S] Note 64r1, *A scale-weighted mean square for the
  signed B22 integrals*, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f.
  These and (16) use [D], the external primitive
  Dirichlet critical-line theorem including conductor
  one, OpenAI family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1. We did
  not rebuild that external input here.
* Note 45, (5), SHA-256
  0b0021424aa4ab232f8d80eb1d32c54df185508ae0625ce4a20711a08113c7c3,
  already uses \(m_q[n]\) and the parity combination
  \(m_q[n]^2+m_{2q}[n]^2\) for the raw physical
  prime-pair sums. Here the original arc subtraction
  changes the power, the multiplier \(q\) and the
  relative parity weight in (11). Note 71, SHA-256
  006fb17dbfaf5077a5db417e268db1b89cb2e835be31343bd36b3564fe724b55,
  gives (15) there for the geometric tail and studies
  first moments on selected labels. Its selected-list
  lower bounds and those of Note 67 do not imply (4).
* For related but different ordinary Goldbach Fourier
  and second-moment estimates, see A. D. Droll,
  Hexagon 2611.01394v1, Lemma 3.2, and T. Zhou,
  L. Zou, K. Yang, X. Miao and T. Yang, Hexagon
  2612.01454v1, Theorem 1.1. The Fourier variable
  in (1) is dual to the **targets** of an already
  arc-restricted bilinear sum.

Nothing here is a lower bound on the number of
Goldbach exceptions or a solution of the signed
pointwise problem.

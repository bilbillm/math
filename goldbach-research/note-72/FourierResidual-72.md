# A single rational term for the Fourier sums of the signed B22 residuals

**Research note 72.** 15 December 2026 UTC. AI-assisted paper draft.

At each frequency we reduce the sum over the target
variable to at most one explicit rational-center term
with error \(O_\epsilon(N^{3/2+\epsilon})\). The term
uses no long prime pairs. For the full original short
coefficients, cancellation in this term gives a uniform
bound of \(O_\epsilon(N^{2339/1536+\epsilon})\) on
the bilateral Vaughan branch. We include the moving
separation gate and all labels in the original range,
without the extra selection in Note 71. We use the
external Dirichlet critical-line theorem [D]. The sums
are signed **across** targets; the result is not
pointwise cancellation at each target.

## 1. Statement

Take integers \(N\le n\le2N\), the circle of mass one,
\(e(x)=\exp(2\pi i x)\), and write \(\|x\|\) for
distance to the nearest integer. Use the notation
of [V] (Note 70):
\[
 \begin{split}
 L&=1+\log N,\quad Y=N^{1/3},\quad
 Q_n=\lfloor n^{1/3}\rfloor,\quad U_n=\lfloor n^{1/16}\rfloor,\\
 \gamma_n&=256Q_n\lfloor\log_2(n+2)\rfloor^2/n,\quad
 F_n=U_n\lfloor n^{111/256}\rfloor,\quad
 d_a=\lfloor\sqrt{F_n/a}\rfloor .
 \end{split}
\]
Remove \(W_n\), the union of arcs of radii \(\gamma_n/q\)
at reduced \(t/q\), \(q\le Q_n\). For
\(n^{1/4}<a,b\le Q_n\) and \(i,j\in\{0,1\}\) take
\[
 \begin{split}
 R_a^0&=\Lambda,\qquad R_a^1=\mu_{>d_a}*\Lambda_{>d_a}*{\bf1},\\
 T_n^{ij}(a,b)
 &=\int_{\mathbb T\setminus W_n} e(-n\theta)
    \sum_{U_n<k\le n/a}R_a^i(k)e(ak\theta)
    \sum_{U_n<l\le n/b}R_b^j(l)e(bl\theta)\,d\theta .
 \end{split}                                                       \tag{1}
\]
Here \(*\) is Dirichlet convolution. No offset is
dropped. Define the complete separated choice
\[
 w_n^*(a,b)=\alpha_n(a)\alpha_n(b)
     {\bf1}_{|\log(b/a)|>(1+\log n)^{3/50}},\qquad
 \alpha_n(a)=-\sum_{d\mid a,\ d\le U_n}\mu(d).                    \tag{2}
\]
For any target interval \(I\subset[N,2N]\) and any
real frequency \(\xi\), put
\[
 \mathcal F_w^{ij}(\xi;I)=\sum_{n\in I}e(n\xi)
                         \sum_{a,b}w_n(a,b)T_n^{ij}(a,b).
\]
All label sums use the range above; weights are
extended by zero outside it. Use \(\lesssim\)
for a bound allowing a factor \(O_\epsilon(N^\epsilon)\)
for every fixed \(\epsilon>0\).

**Theorem 1.** With [D], uniformly in \(I,\xi\),
\[
 \begin{split}
 |\mathcal F_{w^*}^{ij}(\xi;I)|&\lesssim N^{\rho_{ij}},\\
 \rho_{00}&=77/48,\qquad
 \rho_{10}=\rho_{01}=1601/1024,\qquad
 \rho_{11}=2339/1536 .
 \end{split}                                                       \tag{3}
\]
This includes sums over just even targets, and more
generally any single progression with arbitrary modulus,
by averaging translates of \(\xi\).
If there is no reduced \(t/q\) modulo one satisfying
\[
        q\le N^{1/6},\qquad
        \|\xi-t/q\|\le {1\over q N^{5/6}},                        \tag{4}
\]
the bound for the indicated frequency improves to
\(\lesssim N^{3/2}\) for all four choices. To use
this last assertion after restricting to even targets,
check (4) at both shifted frequencies.

Here is the more precise comparison. The following
quantities of [V] use only short arithmetic (parentheses
denote gcd):
\[
 \begin{split}
 h_q(a)&={\mu(q/(q,a))\over\varphi(q/(q,a))},\qquad
                        K_{a,q}=h_q(a)/a,\\
 F_{a,q}(m)&=-\sum_{\substack{r\le d_a\\q\mid ar}}
                {\mu(r)\over ar}\log{m\over ar}
       +\sum_{\substack{r,s\le d_a\\q\mid ars}}
                {\mu(r)\Lambda(s)\over ars},\\
 D^i_{a,q}(\beta)&=\sum_{m=1}^n
              (K_{a,q}+iF_{a,q}(m))e(m\beta),\\
 H^{ij}_{q,n}(w)&=\sum_{a,b} w_n(a,b)
       \int_{\gamma_n/q<|\beta|\le1/2}e(-n\beta)
                           D^i_{a,q}(\beta)D^j_{b,q}(\beta)\,d\beta.
 \end{split}                                                       \tag{5}
\]
The \(i\) multiplying \(F_{a,q}\) is the zero-one
index. The arcs in (4) are disjoint for large \(N\),
by the spacing \(1/(qq')\) for distinct reduced points.
If such a point exists define
\[
     \mathcal H^{ij}_w(\xi;I)=
       \sum_{n\in I}e(n(\xi-t/q))H^{ij}_{q,n}(w);
\]
otherwise put \(\mathcal H=0\).

**Theorem 2.** With [D],
\[
 \begin{split}
   |\mathcal F^{ij}_w(\xi;I)-\mathcal H^{ij}_w(\xi;I)|
                   &\lesssim N^{3/2},\\
   |\mathcal H^{ij}_w(\xi;I)|
                   &\lesssim {N^{2/3}\over q}
                      \min(N,\|\xi-t/q\|^{-1})+N^{4/3}
                           \quad\text{on (4)}.
 \end{split}                                                       \tag{6}
\]
Interpret the minimum as \(N\) at distance zero.
This holds for (2), and more generally under both
of the following conditions.

* For each pair \(a,b\) the supremum plus total
  variation of \(w_n(a,b)\) in \(n\) is \(\lesssim1\).
* Use one box test of the general records of [V],
  Section 1, per target and three-gcd class, or
  a bounded sum of such tests with bounded target
  and class multipliers. Thus for the class
  \(((a,b),(a,n),(b,n))\), each side has fixed
  lists per label with coefficients, vectors and
  target intervals. Sum products of coefficients
  over record pairs active at \(n\) with vector
  sum in the chosen box. Use the polynomial sizes,
  fixed dimension, polynomial coordinate spacing
  and polylogarithm-times-divisor mass bounds
  of [V]. The first condition is on the **result**
  of all choices, including class selection.

In (2) one uses divisor records of weights \(-\mu(d)\),
active when \(d\le U_n\), and two boxes for the
separated log ratio. The possible ratios have
polynomially spaced logarithms. Variation follows
by expanding the two divisor sums: for fixed divisors
and labels the tests are intervals in \(n\), up to
the two orientations. This argument does not apply
to unrestricted changes of weights with \(n\).
In particular (3) is for the original (2), not with
the additional marking or amplitude filters.

## 2. A uniform bound on the centered convolution

We first show why moving cutoffs can be kept in the
Fourier sum. Set \(Q^+=Q_{2N},\ U^+=U_{2N}\).
Let \(p(k)=\log k\) at primes and zero otherwise.
Use [A] (Note 69), (2), writing
\(c_q(m)=\sum_t^*e(-mt/q)\), where the star indicates
reduced numerators modulo \(q\). For \(m\ge1\) put
\[
 \begin{split}
 X_{a,n}(m)&=\sum_{\substack{k>U_n\\ak=m}}p(k)
                   -\sum_{q\le Q_n}K_{a,q}c_q(m),\\
 C_n(a,b)&=\sum_{m=1}^{n-1}X_{a,n}(m)X_{b,n}(n-m).
 \end{split}                                                       \tag{7}
\]
For weights satisfying just the first condition above
we claim
\[
   \left|\sum_{n\in I}e(n\xi)
              \sum_{a,b}w_n(a,b)C_n(a,b)\right|
                              \lesssim N^{3/2}.                   \tag{8}
\]
In particular there is no separability hypothesis
on the pairs in this step.

Use a fixed physical prefix \([1,2N]\) on both sides
of (7), valid because the inputs are positive and
the output is at most \(2N\). Write
\(D(x)=\sum_{m\le2N}e(mx)\), summing from one. For
all labels \(N^{1/4}<a\le Q^+\) consider
\[
 Z_a(\theta)=\sum_{ak\le2N}p(k)e(ak\theta)
     -\sum_{q\le Q_N}K_{a,q}\sum_t^*D(\theta-t/q).
\]
We have, uniformly on the circle,
\[
 \begin{split}
 \sum_a\left(|Z_a(\theta)|
     +\sum_{Q_N<q\le Q^+}|K_{a,q}|\sum_t^*|D(\theta-t/q)|
     +\sum_{k\le U^+}p(k)\right)\lesssim N^{3/4}.                \tag{9}
 \end{split}
\]
To prove this, take a reduced Dirichlet approximant
\(v/s\) to \(\theta\), \(s\le\lfloor\sqrt N\rfloor\)
and \(|\beta|=|\theta-v/s|\le1/(s\lfloor\sqrt N\rfloor)\)
using circular representatives. On each label dyad
the local estimate of [A], (17), gives
\[
 \sum_a\left|\sum_{ak\le2N}p(k)e(ak\theta)
                              -K_{a,s}D(\beta)\right|
                      \lesssim \sqrt{N(Y+s(1+N|\beta|))}
                      \lesssim N^{3/4}.                          \tag{10}
\]
Indeed take \(G=1\), a single physical interval,
\(T_0=1+N|\beta|\) and the term of the squared
sum at \(v\). The local estimate is uniform for
all fixed coefficients of modulus at most one.
For this single point one can choose each coefficient
to align the corresponding summand, giving (10).
The denominator extension from \(Q^+\) to
\(\lfloor\sqrt N\rfloor\) uses exactly [A], (19):
for \(G=1\), [S] (Note 64r1), (7), allows \(s\le N\)
and the displacement through one. [C] (Note 68), (8),
as extended in [A], keeps the nonunit cost \(s A^2\)
on each physical dyad for label scale \(A\), also
when the long scale is smaller. It is absorbed by
\(Ns\) up to logarithms. See also the range check
in [V], Section 5, which only needs \(s\le F_{2N}\).
The discrete model here is the one in [A].

We have
\[
            \sum_a |K_{a,q}|\lesssim 1/q                         \tag{11}
\]
by summing \((a,q)/a\) over multiples of divisors
of \(q\). The cost of the model at \(v/s\) when
\(s>Q_N\) is \(\lesssim N/s\lesssim N^{2/3}\),
even if counted twice. For all other fractions
through \(Q^+\), \(\|\theta-t/q\|\gg\|v/s-t/q\|\)
since \(Q^+=o(\sqrt N)\). At fixed \(q\) the sum of
reciprocal distances over the full grid with equality
omitted is
\[
            \ll q\big(L+1/\|qv/s\|\big),
\]
omitting the last term at zero. By (11) and summing
in periods of \(s\), this costs \(\lesssim Q^++s\)
in total. Finally \(Q^+ U^+\lesssim N^{1/3+1/16}\),
proving (9).

The remaining \(n\)-dependence in the Fourier
polynomial for \(X_{a,n}\) consists of the extra
denominator terms of (9) with \(q\le Q_n\) and
the negative prime terms with \(k\le U_n\).
Each is a fixed polynomial times an interval test.
Expand on both sides and apply orthogonality for
the convolution. For each pair of summands the
\(n\)-sum against \(e(n(\xi-\theta))\) costs
\[
               \lesssim \min(N,\|\xi-\theta\|^{-1})
\]
by the variation hypothesis and partial summation.
The terms of (9) dominate all the fixed polynomial
moduli. Thus (8) follows by squaring (9) and
integrating against this last kernel of mass
\(O(L)\).

## 3. All the rational centers but one

By [V], (5), first line, with (7), the original
Fourier sum is the sum for \(C+D^\partial+\Delta^{ij}\)
up to \(O_\epsilon(N^{3/2+\epsilon})\). Indeed use
the record hypothesis, then Cauchy over \(n\) with
the squared bound \(O_\epsilon(N^{2+\epsilon})\).
In \(D^\partial\) the discrete full-period integral
for \(D^0_{a,q}D^0_{b,q}\) with phase \(e(-n\beta)\)
is \((n-1)K_{a,q}K_{b,q}\). Replace the subtracted
continuous central integral there by its discrete
version. Before the \(K\) factors, the discrete
sum \(\sum_{m=1}^n e(m\beta)\) differs from
\(\int_0^n e(x\beta)\,dx\) by \(O(1)\) on
\([-1/2,1/2]\) by the geometric formulas, and
each has integral of the modulus \(O(L)\). Hence
by (11) and \(|c_q(n)|\le(q,n)\), the cost per
target is
\(\lesssim\sum_{q\le Q^+}(q,n)/q^2\lesssim1\).
The continuous product with phase is just the
sine-square kernel of [A], (3).

Put \(F=F_{2N}\ll N^{127/256}\). Combining the
two corrections leaves, by (8),
\[
 \mathcal F_w^{ij}(\xi;I)=
   \sum_{q\le F}\sum_t^*\sum_{n\in I}
       e(n(\xi-t/q))\,J_{q,n}
           +O_\epsilon(N^{3/2+\epsilon}),                       \tag{12}
\]
where \(J_{q,n}=H^{ij}_{q,n}(w)\) for \(q\le Q_n\),
and otherwise
\[
 J_{q,n}=\sum_{a,b}w_n(a,b)\int_{-1/2}^{1/2}e(-n\beta)
         (D^i_{a,q}D^j_{b,q}-D^0_{a,q}D^0_{b,q})\,d\beta .
\]
In particular for \(q\le Q_n\) the two subtracted
\(D^0D^0\) terms give precisely the required cancellation
on the displacement tail.

For a sequence in \(n\) let \(\|\cdot\|_{\rm v}\)
be its supremum plus its total variation, a
submultiplicative norm. We have
\[
  |J_{q,n}|\lesssim {N\over q^2}\min(1,q/Y),
  \qquad \|J_{q,\cdot}\|_{\rm v}\lesssim N/q^2.                   \tag{13}
\]
To check this, denote by \(\lambda^i_{a,q,l}(n)\),
\(l=0,1\), the two scalar coefficients of \(1,\log m\)
in \(K_{a,q}+i F_{a,q}(m)\). Over all labels in
the fixed ambient range,
\[
          \sum_a\|\lambda^i_{a,q,l}\|_{\rm v}\lesssim1/q.         \tag{14}
\]
Indeed use (11), the monotone tests on \(d_a\) and
the sum of \(L\tau(f)^2/f\) over multiples \(f\)
of \(q\) up to \(F\), writing \(f=ar\) or \(ars\).
For the remaining kernels take
\[
      D_n^{[l]}(\beta)=\sum_{m=1}^n(\log m)^l e(m\beta),
                      \quad l=0,1,
\]
using unit weights at \(l=0\). Their moduli are
\(\ll L\min(N,|\beta|^{-1})\) by partial summation.
This proves the size bound in (13) by integrating
the product, since \(\gamma_n\asymp Y L^2/N\).
For variation the full-period convolution is
monotone of size \(O(NL^2)\). In the central integral
at fixed radius each step in \(n\) costs \(O(L^C)\)
for some absolute \(C\), by bounding newly added
terms by \(L\) up to a constant and using
\(|e(-\beta)-1|\ll|\beta|\). The changes in radius
cost in total
\[
  \ll L^2 q\,{{\rm Var}(\gamma_n)\over(\min\gamma_n)^2}
                                                   \ll NL^C
       \qquad (q\le Q^+)
\]
since the variation of \(\gamma_n\) is
\(O(YL^2/N)\) by monotonicity of numerator and
denominator separately. The threshold \(q=Q_n\)
requires at most one switch. With (14) and the
weight hypothesis this proves (13).

Set aside a closest reduced point \(\eta_*=t_*/s\)
among the fractions through \(F\), resolving a tie
arbitrarily. For every other reduced point one has
\[
          \|\xi-t/q\|\ge \tfrac12\|\eta_*-t/q\|.
\]
Thus by (13) and partial summation the combined cost
of these other points in (12) is at most
\[
       \lesssim N\sum_{q\le F}{1\over q}
            \big(L+1/\|q\eta_*\|\big)
             \lesssim NF\lesssim N^{3/2},                        \tag{15}
\]
using the grid estimate of Section 2 and omitting
the reciprocal at zero. For example one may bound
each nonzero reciprocal by \(s\). At the closest
point itself the size bound in (13) suffices if
\(s>N^{1/6}\), as \(N^2/(sY)\le N^{3/2}\).
Any point satisfying (4) must be uniquely closest
even among denominators through \(F\), by
\(2F<N^{5/6}\) and the rational spacing.

## 4. A slowly varying displacement tail

For \(q\le N^{1/6}\) we justify the narrower width
in (4); using just the variation in (13) would lose
here. On \(0<|\beta|\le1/2\) put
\[
 k(\beta)={e(\beta)\over e(\beta)-1},\qquad
 B_0(\beta)=1,\quad
 B_1(\beta)=\sum_{m=1}^{2N}\log(1+1/m)e(m\beta).
\]
Then for \(l=0,1\)
\[
 D_n^{[l]}=k(\beta)
      \big(e(n\beta)(\log n)^l-B_l(\beta)\big)
                         +O(1/(N|\beta|^2)).                    \tag{16}
\]
This is exact at \(l=0\); at \(l=1\) Abel summation
gives the exact formula with upper limit \(n-1\)
in \(B_1\). The extra sum is \(O(1/(N|\beta|))\)
before multiplication by \(k\). Also
\(|B_l|\ll L,\ |B'_l|\ll1/|\beta|\) by partial
summation, since \(m\log(1+1/m)\) is bounded
monotone.

Let \(\delta_n=\gamma_n/q\). For either pair
\(l,l'\), the integral in (5) with factors
\(D_n^{[l]},D_n^{[l']}\) in place of the two
labeled sums equals
\[
  -\int_{\delta_n<|\beta|\le1/2} k(\beta)^2
       \big(B_l(\beta)(\log n)^{l'}
             +B_{l'}(\beta)(\log n)^l\big)\,d\beta
             + O\left({L^2\over N\delta_n^2}\right).              \tag{17}
\]
Indeed \(N\delta_n\gg1\), and replacing either
sum by (16) costs within the stated error by
direct integration. The two omitted terms with
phases \(e(\pm n\beta)\) obey the same bound by
one integration by parts: their amplitudes and
first derivatives are \(O(L^2|\beta|^{-2})\)
and \(O(L^2|\beta|^{-3})\), respectively.
The displayed main term has variation norm
\(O(L^2/\min\delta_n)\) by the variation bound on
\(\gamma_n\) and monotonicity of \(\log n\).

Consequently (14) shows that \(H^{ij}_{q,n}(w)\)
is the sum of a sequence with variation norm
\(\lesssim N^{2/3}/q\) and one of supremum
\(\lesssim 1/(N\min\gamma_n^2)\lesssim N^{1/3}\).
Partial summation proves the second estimate in (6)
for any numerator at this denominator. When
\(\|\xi-t/q\|>1/(qN^{5/6})\) the same bound
is \(\lesssim N^{3/2}\). Apply this at the
remaining point of Section 3 to prove (6).

## 5. Cancellation in one short coefficient

We now prove (3). Put \(U=U_n\) and
\[
             D_*=N^{125/1536}.
\]
We have \(d_a\gg D_*\) throughout, since
\((127/256-1/3)/2=125/1536\). For \(q\le N^{1/6}\)
and any fixed polynomial range \(|t|\le N^C\)
we claim, for \(l=0,1\),
\[
   \left|\sum_{n^{1/4}<a\le Q_n}
      \alpha_n(a)a^{it}\lambda^i_{a,q,l}(n)\right|
                   \lesssim (q U D_*^i)^{-1/2}.                  \tag{18}
\]
In particular when \(i=1\) both the cutoff in
\(\alpha\) and the Vaughan cutoff supply savings.

We record the elementary applications of [D] that
will be used. At conductor one, for every fixed
small \(\delta>0\), \((z-1)\zeta(z)/(z+1)\)
and its inverse have moduli \(\lesssim1\) on
\(1/2+\delta\le\Re z\le2\) at polynomial heights.
This follows as in [A], (28): [D] gives a nonzero
pole-removed function on \(\Re z>1/2\), polynomially
bounded on the disks centered at \(2+i\Im z\) of
radius \(3/2-\delta/8\) by partial summation. The
logarithm bounded on the inner disk of radius \(1/2\)
is \(O_\delta(L)\) on radius \(3/2-\delta/4\)
by Borel--Carathéodory. Three circles at
\(3/2-\delta/2\) gives \(O_\delta(L^{1-c_\delta})\)
for some \(c_\delta>0\), which suffices.

For \(x\ge1\), \(w\) a positive integer, and
\(x,w,|t|\) in fixed polynomial ranges, this gives
\[
 \begin{split}
 \sum_{m\le x}m^{it}
        &=\int_0^x u^{it}\,du+O_\epsilon(N^\epsilon\sqrt x),\\
 \left|\sum_{\substack{m\le x\\(m,w)=1}}\mu(m)m^{it}\right|
        &\lesssim \sqrt x .
 \end{split}                                                       \tag{19}
\]
Indeed use truncated Perron for
\(\zeta(z-it)\) and
\(\zeta(z-it)^{-1}\prod_{p\mid w}(1-p^{-z+it})^{-1}\)
respectively, with product over primes.
On \(\Re z\ge1/2+\delta\) the finite product is
\(\lesssim1\) by the divisor bound. Take the
outer half-integer \(x'=\lfloor x\rfloor+1/2\),
\(x\ge3\), height \(T=N^{C'}\) with \(C'\)
sufficiently large compared with the polynomial
ranges, and move from \(1+1/\log x'\) to
\(1/2+\delta\). The absolute coefficients are
at most one, giving truncation cost
\(O(x'L^2/T)\) by the half-integer gap and
harmonic summation. The horizontal sides cost
\(\lesssim x'/T\); the new vertical integral
costs \(\lesssim (x')^{1/2+\delta}\).
Only the first series has a pole, with contribution
\((x')^{1+it}/(1+it)\); replacing \(x'\) by \(x\)
costs \(O(1)\). Choose \(\delta\) arbitrarily small.
The argument also works in terms of \(x\) alone
for untwisted sums with \(w\) polynomial in \(x\).

Consequently for any subinterval \(J\subset[R,2R)\),
\(R\) in a fixed polynomial range,
\[
 \left|\sum_{\substack{r\in J\\w\mid r}}
            {\mu(r)\over r}r^{it}(\log r)^l\right|
                       \lesssim (wR)^{-1/2},\qquad l=0,1.        \tag{20}
\]
For squarefree \(w\le2R\) write \(r=wm\)
with \((m,w)=1\) and apply (19) and partial
summation. Otherwise the sum is zero.
The untwisted tails beyond \(R\ge1\) satisfy the
same estimate for \(R\le N^8\) by dyadic summation,
using the \(x\)-version beyond \(N^8\) for the
moduli \(w\le N^{1/6}\) needed below. Explicitly on
dyads \(R'\ge N^8\) the loss can be taken
\(O_\epsilon((R')^\epsilon)\). The convergent
untwisted full sums are
\[
 \sum_{w\mid r}{\mu(r)\over r}=0,\qquad
 \sum_{w\mid r}{\mu(r)\log r\over r}=-{\mu(w)\over\varphi(w)},
                                                                    \tag{21}
\]
summing \(r\ge1\). For squarefree \(w\) use the
value and negative derivative at one of
\(\mu(w)w^{-z}\zeta(z)^{-1}\prod_{p\mid w}
(1-p^{-z})^{-1}\); (19) justifies convergence there.
For other \(w\) both vanish.

On any subinterval \(J\) of a label dyad
\([A,2A)\) in the ambient range, we have
\[
   \left|\sum_{\substack{a\in J\\ g\mid a}}
              {\alpha_n(a)\over a}a^{it}\right|
                     \lesssim (gU)^{-1/2}
                         \qquad(1\le g\le q).                    \tag{22}
\]
Indeed expand (2). For \(d\le U,\ f=[g,d]\)
with square brackets denoting lcm, the sum over
multiples of \(f\) without \(\alpha_n\) equals
\[
       {1\over f}\int_J x^{-1+it}\,dx
                     +O_\epsilon(N^\epsilon/\sqrt{Af}).
\]
Use (19) on the scale \(A/f\) and partial summation
only for the inverse weight; for \(f>A\) this follows
directly. The errors in (22) are
\[
 \lesssim {1\over\sqrt{gA}}
       \sum_{r\mid g}\sqrt r\sum_{\substack{d\le U\\r\mid d}}
                         {1\over\sqrt d}
 \lesssim \sqrt{U/(gA)}\le (gU)^{-1/2}
\]
for large \(N\). For the main term,
\[
   \sum_{d\le U}{\mu(d)\over[g,d]}
      ={1\over g}\sum_{r\mid g}\varphi(r)
               \sum_{\substack{d\le U\\r\mid d}}{\mu(d)\over d}
          \ll_\epsilon {N^\epsilon\over\sqrt{gU}}
\]
by (20)–(21). This proves (22). Enforcing
\((a,q)=g\) instead, for \(g\mid q\), preserves
the bound by inversion over divisors of \(q/g\);
a further weight \(\log a\) is harmless by
partial summation.

At fixed \((a,q)=g\), write \(w=q/g\).
For \(i=0\) multiply (22) by
\(|\mu(w)|/\varphi(w)\lesssim1/w\) and sum over
\(g\mid q\). This proves (18) for that case.
For \(i=1\) put
\[
 P_{w,l}(D)=\sum_{\substack{r>D\\w\mid r}}
                       {\mu(r)\over r}(\log r)^l .
\]
Apply (21) in (5). The exact identity is
\[
 \begin{split}
 a(K_{a,q}+F_{a,q}(m))
    &=(\log m-\log a) P_{w,0}(d_a)-P_{w,1}(d_a)\\
    &\quad-\sum_{s\le d_a}{\Lambda(s)\over s}
                         P_{w/(w,s),0}(d_a).
 \end{split}                                                       \tag{23}
\]
In particular the constant \(h_q(a)\) has canceled.
The \(r\) tails may be truncated at \(N^8\) with
error \(\lesssim N^{-4}\) in the scalar coefficients
on this scale by (20). The conditions remaining in
(23) are
\[
                      ar^2>F_n,\qquad as^2\le F_n
\]
with the second used only for the last term. We
can first restrict \(r\gg D_*\).

For precision, every such product test separates
into twists of its variables of polynomial frequencies
and logarithmic total mass, with error \(O(N^{-40})\).
In the log coordinate the products are bounded by
\(O(L)\) in logarithm and are positive integers of
polynomial size. Place a boundary at the log of a
half-integer, truncate the other end outside the
range, and smooth the interval by convolution with
a smooth unit-mass bump of sufficiently small
inverse-polynomial radius that no tested value changes.
The Fourier transform has bounded low-frequency
mass up to \(O(L)\), decay \(O(1/|t|)\) by variation
and rapid decay beyond the inverse radius by
the bump. Truncating at a sufficiently large power
of \(N\) proves the assertion, with the indicated
error negligible even by absolute summation in
(23). This separation can therefore be used
before estimating either the label or the tail.

For each twist use (22) on \(a\) with the exact
gcd, and (20) on dyads of \(r\) with \(r\gg D_*\).
For the last term sum absolutely in \(s\), using
\[
       \sum_{s\le\sqrt{F_n}}{\Lambda(s)\over s}\sqrt{(w,s)}
          \lesssim \sum_{u\mid w} u^{-1/2}\lesssim1 .
\]
Thus the cost for a fixed \(g\) in (18) is
\(\lesssim(gU)^{-1/2}(wD_*)^{-1/2}\).
Sum over the divisors of \(q\) to prove (18).

## 6. Combining the savings

At fixed \(n\) separate the two orientations of the
strict ratio test of (2) by the same Fourier argument.
The possible log ratios are polynomially spaced
when distinct. Even if the boundary is a tested
ratio, use the midpoint of the gap that retains
exactly the specified set; the empty or full test
is immediate. Thus (18) on the two sides gives
\[
 \left|\sum_{a,b} w_n^*(a,b)
          \lambda^i_{a,q,l}(n)\lambda^j_{b,q,l'}(n)\right|
       \lesssim {1\over qU D_*^{(i+j)/2}} .
\]
The absolute integral of each unweighted kernel
in (5) is \(\lesssim q N^{2/3}\) by the geometric
bound used for (13). Consequently, at the possible
point of (4),
\[
             |H^{ij}_{q,n}(w^*)|
                  \lesssim {N^{2/3}\over U D_*^{(i+j)/2}} .
\]
Summing over \(n\) and applying (6) gives
\[
       |\mathcal F_{w^*}^{ij}(\xi;I)|
       \lesssim N^{3/2}
           +N^{5/3-1/16-125(i+j)/3072},
\]
as asserted. These bounds do not require an
exceptional set of frequencies. They do not bound
the sum of **absolute values** over targets by (3).

## 7. Inputs and distinctions

* [D] is the external primitive Dirichlet critical-line
  theorem, including conductor one, in OpenAI family 384,
  commit 0a7d702ba75db81ba09de7600adeefcd637588c1. It is
  an input; no rebuild of this dependency is claimed.
* [V] Note 70, SHA-256
  9a15b1be4d1d872eeaa2e2f57723b278844aa3aad16936c93e9506a24e493b7e,
  supplies the corrected comparison for either long
  weight. [A] Note 69, SHA-256
  e2766872185b2ed8976bf4e1d6ea3a290f3972fb63bf792a9d33a29b0a934ad1,
  gives the arithmetic centering and local estimates.
  See also [S] Note 64r1, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  and [C] Note 68, SHA-256
  ef54fff240e9ab694e9b21099676a1449a92559211998d2a6e72647deba5e502.
* A. D. Droll, Hexagon 2611.01394v1, Lemmas 2.3 and 3.2,
  already has the centered \(3/4\) Fourier bound at
  the cube-root cutoff in the ordinary one-label model.
  Here (9) sums **absolute values over short labels**
  and leads to (8) on the target variable with moving
  cutoffs. Neither centering nor the ordinary exponent
  is claimed as new. Note 71 treated first moments
  on particular selected families, not (3) on the
  complete separated weights.

The full signed bilateral residual at every even target
remains open. The present estimates concern Fourier
sums of that residual, not the ordinary Goldbach
nonrepresentation count.

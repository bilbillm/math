# Aggregating small-prime profiles in the signed B22 problem

**Research note 57.** 15 December 2026 UTC. AI-assisted paper
draft. We let the two short labels have arbitrary nontrivial
parts on primes at most a power of the logarithm, and exclude
all further prime factors through a moving cutoff. The exact
absolute-mass scale depends on how much of a random divisor
sum is predictable from the prime divisors of the target.
We give a target-specific coefficient, its smallest and largest
orders, a uniform upper bound for every target and asymptotic
formulae for both physical signs outside one small exceptional
set. The signed estimate allows arbitrary tests of the two
profiles and moving intervals, separately in every cell.

## 1. The mass and its scale

Let \(n\) be large and even; fix \(0<\epsilon<1/5\) and
\(A>0\). All logs are natural unless indicated. Put
\[
 \begin{split}
 L=\log n,\quad T=L^A,\quad D=\log T,\quad
           L^\epsilon\le W\le L^{1-\epsilon},\quad Z=e^W,\\
 Q=\lfloor n^{1/3}\rfloor,\quad U=\lfloor n^{1/16}\rfloor,
 \qquad \alpha(a)=-\sum_{\substack{d\mid a\\d\le U}}\mu(d).
 \end{split}
\]
The labels satisfy the original separated test
\[
    n^{1/4}<a,b\le Q,\qquad
         |\log(b/a)|>(1+L)^{3/50},                              \tag{1}
\]
and the following additional test:
\[
 a=Hy,\quad b=Kv,\quad
 H,K>1\ \text{supported on primes at most }T,\qquad
 P^-(yv)>Z .                                                     \tag{2}
\]
Here \(P^-\) is least prime, \(P^-(1)=\infty\). Factorizations
in (2) are unique. Neither equal radicals nor a fixed number
of small primes is required. At one cell \((H,K)\) let
\(T_{\pm,H,K}\) be the sum
\[
 \sum_{\substack{(1),(2)\\ap+bl=n\\p,l>U\ {\rm prime}}}
       (\pm\alpha(a)\alpha(b))_+\log p\log l,\qquad x_+=\max(x,0),
                                                                    \tag{3}
\]
and let \(P_{H,K}\) be its positive minus negative versions.
Dropping indices denotes summation over cells. We also use
the signed deep quantities \(D^R_{H,K}\) of Note 55 with
(2) here in place of the fixed-radical test. Explicitly they
sum \(\alpha(a)\alpha(b)\) times
\[
 \begin{split}
 \int_{\mathbb T\setminus\mathcal W_n}F_a(\xi)F_b(\xi)e(-n\xi)d\xi,
   \qquad F_a(\xi)=\sum_{U<i\le n/a}R(a,i)e(ai\xi),\\
 R(a,i)=\Lambda(i)\quad\text{or}\quad
       V(a,i)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(i),
 \qquad d_a=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\right\rfloor
 \end{split}
\]
over (1)–(2). Here \(e(x)=\exp(2\pi i x)\); the arcs removed
from the unit circle are those about reduced fractions with
denominator \(q\le Q\) and radius
\(256Q\lfloor\log_2(n+2)\rfloor^2/(qn)\). The deep quantities
include offset zero. They are not split into physical signs.

A further gate \(\mathcal B\) may impose one interval each on
\(a,b,\log(b/a)\), with arbitrary endpoint conventions. Write
\(\mathcal A_n(\mathcal B)\) for the area of the resulting
part of (1) in the real coordinates \((\log a,\log b)\);
without further tests this is \(L^2/144+O(L^{1+3/50})\).
Sums with the gate appended are restricted accordingly.

Here and below \(b_g(u),J_g\) are as in Note 56: for
squarefree \(g>1\),
\[
 b_g(u)=\sum_{d\mid g,\ \log d\le u}\mu(d),\qquad
 J_g=\int_{\mathbb R}|b_g(u)|du,\qquad b_1=0,\quad J_1=0.
\]
Set \(h=(H,K),\ r=H/h,\ s=K/h\), and when \(h\mid n\)
put \(m=n/h\). Parentheses and brackets denote gcd and lcm.
Define
\[
 \begin{split}
 \mathfrak S(x)&=\prod_{p\mid x}\frac p{p-1}
             \prod_{p\nmid x}\left(1-\frac1{(p-1)^2}\right),\\
 C_{H,K}(n)&=
 \begin{cases}
   \mathfrak S(rsm)/[H,K]&h\mid n,\ (rs,m)=1,\\
   0&\text{otherwise},
 \end{cases}\\
 \mathcal K(n,T)&=\sum_{H,K} C_{H,K}(n)
                 J_{\operatorname{rad}H}J_{\operatorname{rad}K}.
 \end{split}                                                     \tag{4}
\]
Sum over all \(H,K\) as in (2), without size limits in (4).
They need not occur in the physical label ranges.

**Theorem 1.** For every target, uniformly in \(W\),
\[
 T_++T_-+
 \sum_{H,K}\sup_{\mathcal B}
       (|D^\Lambda_{H,K}(\mathcal B)|+|D^V_{H,K}(\mathcal B)|)
          \ll \frac{nL^2}{W^4}\mathcal K(n,T).                    \tag{5}
\]
Write \(X=\log N\). Outside a single set of
\(O(N\exp(-c X^{c'}))\) targets in \(N\le n\le2N\),
uniformly over the same \(W\),
\[
 \sum_{H,K}\sup_{\mathcal B}
 \big(|P_{H,K}(\mathcal B)|+|D^\Lambda_{H,K}(\mathcal B)|
                         +|D^V_{H,K}(\mathcal B)|\big)
                 \ll n\exp(-cL^{c'}).                            \tag{6}
\]
For those nonexceptional targets, if in addition
\(W\ge L^{\alpha_2+\epsilon}\), \(\alpha_2=1-1/(2\log2)\),
we have, with \(\pi_Z=\prod_{p\le Z}(1-1/p)\),
\[
 \begin{split}
 \sum_{H,K}\sup_{\mathcal B}\left|
 T_{\pm,H,K}(\mathcal B)-
  \frac{n\pi_Z^4}{2}\mathcal A_n(\mathcal B)\,
        C_{H,K}(n)J_{\operatorname{rad}H}J_{\operatorname{rad}K}
                   \right| \ll \frac{nL^2}{W^4}L^{-c''}.
 \end{split}                                                     \tag{7}
\]
All constants may depend on \(A,\epsilon\);
\(c,c',c''>0\). In particular the uncut signs satisfy
\[
        T_\pm\sim\frac{e^{-4\gamma}}{288}
                  \frac{n L^2}{W^4}\mathcal K(n,T),              \tag{8}
\]
with Euler's constant \(\gamma\), in the range of (7).
The suprema in (6)–(7) allow gates to depend on the cell
and target.

**Theorem 2.** Let \(G\) be the product of the primes
\(p\le T\) selected independently with probabilities \(1/p\).
Let \(\mathcal F_n\) record just the selections among the
primes dividing \(n\). Then
\[
 \begin{split}
 \mathcal K(n,T)&\asymp_A D^2\,
          \mathbb E\!\left[(\mathbb E[J_G\mid\mathcal F_n])^2\right],\\
 \frac{D^{4-2\delta}}{(1+\log D)^3}&\ll_A \mathcal K(n,T)
                          \ll_A D^4,\qquad
        \delta=1-\frac1{\log2}+
                \frac{\log(1/\log2)}{\log2}.
 \end{split}                                                     \tag{9}
\]
The square is **inside** the outer expectation. The lower
order is attained within constant factors whenever
\(\sum_{p\le T,\ p\mid n}1/p\le C\), with constants also
depending on \(C\). The upper order is attained whenever
all primes through \(T^\eta\) divide \(n\), for fixed
\(0<\eta\le1\), allowing dependence on \(\eta\). Both orders
are attained on nonexceptional targets.

Thus the absolute threshold in (2) is
\[
 W(n)=\sqrt L\,\mathcal K(n,T)^{1/4}.
\]
If \(W/W(n)\to\infty\), (5) is \(o(n)\) for every target.
If \(W/W(n)\to u\in(0,\infty)\), then off the exceptional
set \(T_\pm/n\to e^{-4\gamma}/(288u^4)\), by (8). If
\(W/W(n)\to0\), both physical signs divided by \(n\) tend
to infinity there: below the range of (7) use monotonicity
in \(W\) and compare at \(L^{\alpha_2+\epsilon}\), since
\(\alpha_2+\epsilon<1/2\). The ordinary scale for targets
with bounded reciprocal prime sum and the worst-target
scale are respectively
\[
  \sqrt L\,\frac{D^{1-\delta/2}}{(1+\log D)^{3/4}}
          \quad\text{and}\quad \sqrt L\,D .                     \tag{10}
\]
They differ from the fixed-common-radical worst scale
\(\sqrt L(\log L)^{1/4}\) in Note 55. At either scale in
(10) the labels (2) avoid all the marking bands of any
fixed mesh of Note 50: small-prime logs are at most
\(A\log L\), while the next ones exceed \(W\). These are
not all unmarked labels.

## 2. Exact local law and the two extreme orders

Write \(\mathfrak S_{>T}(n)\) for the part of the product in
(4) above \(T\). This is \(\asymp_A1\): use Mertens between
\(T\) and \(L^2\) if that interval is nonempty, and bound
the number of prime factors beyond \(L^2\) by \(L/\log2\).
Let \(G_1,G_2\) be squarefree products generated independently
**across primes** by the following two-bit rule at \(p\le T\):
\[
 \begin{array}{c|ccc}
     &11&10,\ 01\ \text{(each)}&00\\ \hline
  p\mid n&1/p&0&1-1/p\\
  p\nmid n&0&1/p&1-2/p .
 \end{array}                                                     \tag{11}
\]
Both marginals have the law of \(G\). We claim the identity
\[
       \mathcal K(n,T)=\mathfrak S_{>T}(n)\pi_T^{-2}
                                    \mathbb E[J_{G_1}J_{G_2}].    \tag{12}
\]
The zero convention at one permits the missing trivial
profiles. For \(p\mid n\), the weight of \(00\) before
normalization is \(p/(p-1)\); that of \(11\) is \(p/(p-1)^2\)
by the local computation in Note 55 (27). Explicitly, for
\(v=v_p(n)\), equal positive exponents below \(v\), equal to
\(v\), and unequal with minimum \(v\) give respectively
\[
 \frac p{p-1}\sum_{i=1}^{v-1}p^{-i},\qquad
 p^{-v}\left(1-\frac1{(p-1)^2}\right),\qquad
              \frac{2p}{p-1}\sum_{j>v}p^{-j}.
\]
The remaining nonzero-bit cases are impossible. If \(p\nmid n\),
then \(p>2\); the weights are \(1-1/(p-1)^2\) for \(00\)
and \(p/(p-1)^2\) each for \(10,01\), by a geometric sum.
Both normalizers are \(p^2/(p-1)^2\), proving (12). Absolute
convergence follows also from the finite prime set and
geometrically decaying exponent weights.

We need two one-variable estimates:
\[
  \mathbb E J_G \asymp
         \frac{D^{1-\delta}}{(1+\log D)^{3/2}},
      \qquad \mathbb E J_G^2\asymp D^2 .                         \tag{13}
\]
The second follows from Note 56 (3) at \(s=2\), using odds
\(w_p=1/(p-1)\) and normalizer \(1/\pi_T\asymp D\).
For the first use Aquila's ordinary first absolute moment
at fixed cutoff [A, Theorem 1 and Corollary 2]. In the
independent model with all primes through \(e^u\) present
with probability \(1/p\), the expectation of
\(|M_{e^u}|\) is
\[
            \asymp F(u)=(1+u)^{-\delta}
                          (1+\log(1+u))^{-3/2},\quad u\ge0.
\]
Indeed for each cutoff it is the natural-density limit
by the Chinese remainder theorem, with uniform moment
bounds as the cutoff varies. Here \(M_{e^u}(1)=1\).
For \(u\le D\) our list gives this same expectation.
Integrate over \([0,D]\), subtracting at most \(D\pi_T\)
for \(G=1\), to get the lower bound. For general \(u\ge0\),
conditioning out primes above \(T\) through \(e^u\) costs
at most \(O(1+u/D)\), so
\[
            \mathbb E |M_{e^u}(G)|\ll(1+u/D) F(u).
\]
To control the infinite integral note \(b_g(u)=0\) at
\(u\ge\log g\). Insert \(e^{-u/D}g^{1/D}\) in an upper
bound for \(|b_g(u)|\), now using \(|M_{e^u}(g)|\).
Expand the new odds as \(w_p+v_p\), where
\(v_p=(p^{1/D}-1)/(p-1)\), \(\sum_{p\le T}v_p\ll1\).
If \(a\) is the product on the \(v\)-part and \(b\) on the
\(w\)-part, then
\[
        |M_{e^u}(ab)|\le\sum_{\substack{d\mid a\\\log d\le u}}
                                     |M_{\exp(u-\log d)}(b)|
           \quad ((a,b)=1).
\]
Drop the coprimality after this bound. Integrating after
the shift \(x=u-\log d\), the cost is bounded by
\[
 \prod_{p\le T}(1+2v_p)\int_0^\infty
                  e^{-x/D}(1+x/D)F(x)\,dx\ll D F(D).
\]
For the final integral split at \(\sqrt D,D\) and use
\(\delta<1/2\). This proves (13).

To compare (11) with independent residual lists, condition
on \(a\), the selected product from the primes dividing \(n\),
and denote the residual set of available primes by \(\mathcal U\).
All its primes are odd. Let \(R\) now denote a single random
residual product, with the independent Bernoulli marginals;
write \(\pi_{\mathcal U}=\Pr(R=1)\) and
\(F_a=\mathbb E_R J_{aR}\). Put
\[
                     M_n=\mathbb E_a F_a^2 .
\]
Under two independent residual lists, the law (11) for
these bits has density zero on pairs with a common prime,
and otherwise at least
\[
                \prod_{p\in\mathcal U}
                      \frac{1-2/p}{(1-1/p)^2}\gg1.              \tag{14}
\]
For the reverse comparison the ratios at \(10,01\) are
\(p/(p-1)\), which need not have bounded product. We instead
use the following argument.

If \(a>1\) the elementary translation inequality
\(J_{gp}\le2J_g\) for \(g>1,\ p\nmid g\), from
\(b_{gp}(u)=b_g(u)-b_g(u-\log p)\), gives for the
\(J_{aR}\)-weighted law of \(R\) that
\(\Pr(p\mid R)\le 2/(p+1)\). Consequently two independent
weighted lists are coprime with probability at least
\[
                  1-\sum_{p\ {\rm odd}}\frac4{(p+1)^2}
                   \ \ge\ 1-\sum_{j\ge2}j^{-2}>0.
\]
It also gives
\(\mathbb E[ R/\varphi(R)]\ll1\) in the weighted law:
for squarefree \(d\) on \(\mathcal U\), the weighted
probability of containing \(d\) is at most
\(\prod_{p\mid d}2/(p-1)\), by stripping off \(d\)
and comparing with lists avoiding it. Expand
\(R/\varphi(R)=\sum_{d\mid R}1/\varphi(d)\).
As the density in (14) is always at most the product of
the two totient ratios, the conditional joint expectation
is \(\asymp F_a^2\).

For \(a=1\), write \(S=F_1/\pi_{\mathcal U}\), so that
\(S=\sum_R J_R/\varphi(R)\) over residual squarefree lists.
The empty list contributes zero. If \(S\ge10D\), the
probability a prime is selected under the \(J_R\)-weight
is at most \((2+D/S)/(p+1)\). Indeed the sum over lists
containing \(p\) is bounded by \(1/(p-1)\) times twice
the sum avoiding \(p\), plus \(\log p/(p-1)\) from the
singleton. The same coprimality bound works, since
\((2.1/2)^2\sum_{j\ge2}j^{-2}<1\). For the upper bound,
for every \(S\ge0\) the stripping argument gives
\[
 \mathbb E_R[J_R R/\varphi(R)]
   \le \pi_{\mathcal U}\sum_{d}
          \frac{2^{\omega(d)}}{\varphi(d)^2}(S+\log d)
   \ll \pi_{\mathcal U}(S+1),
\]
using \(J_d\le2^{\omega(d)}\log d\) when stripping off
the whole list. Thus if \(S<10D\), both the joint and
the independent contributions from \(a=1\), including
its probability, are
\[
       \ll \Pr(a=1)\pi_{\mathcal U}^2 D^2\ll D,
\]
since \(\Pr(a=1)\pi_{\mathcal U}=\pi_T\).
This is negligible by (13), as
\[
       (\mathbb E J_G)^2\le M_n\le \mathbb E J_G^2 .
\]
We obtain \(\mathbb E[J_{G_1}J_{G_2}]\asymp M_n\), proving
(9) by (12)–(13).

If the reciprocal sum over the shared prime set is at most
\(C\), then \(\Pr(a=1)\gg_C1,\ \pi_{\mathcal U}\ll_C 1/D\).
Consequently \(F_1\ll_C\mathbb E J_G\), and
\[
        F_a\le 2^{\omega(a)}
                       (F_1+\pi_{\mathcal U}\log a).
\]
The mean over \(a\) of \(4^{\omega(a)}(1+\log a/D)^2\)
is \(O_C(1)\), since \(\log a/D\le\omega(a)\) and the
reciprocal sum is bounded. This proves the smaller order.
For the larger order, conditional second moments can only
increase when the conditioning records more coordinates.
If every prime through \(T^\eta\) divides \(n\), condition
first on these coordinates alone. The probability that no
larger prime of the list is chosen is
\(\pi_T/\pi_{T^\eta}\asymp_\eta1\). Nonnegativity and
(13) applied at \(T^\eta\) give \(M_n\gg_\eta D^2\).

To see the orders on nonexceptional targets, the mean of
\(\sum_{p\le T,p\mid n}1/p\) over the even integers in the
dyad is bounded by an absolute constant, by counting
multiples, so a positive fraction has bounded sum.
For the other end choose fixed \(\eta>0\) so small that
\(A\eta<\min(1,c')\) with the exponent of (6)–(7).
All multiples of the primorial through \((2X)^{A\eta}\)
in the dyad are eligible, and its size
\(\exp(O(X^{A\eta}))\) ensures not all are exceptional.
This proves the claims of Theorem 2.

## 3. Estimates valid for each target

We use the following elementary summability repeatedly.
For each fixed \(B>0\) and some constant \(C_B\),
\[
 \sum_{H,K}
 \frac{(\tau(H)\tau(K)(1+\log(HK)))^B}
      {[H,K]^{1-1/D}}\ll_B D^{C_B}.                            \tag{15}
\]
Indeed \(1+\log(HK)\le1+2\log[H,K]\), so remove this
power at cost \(O_B(D^B[H,K]^{1/D})\). The resulting
Euler product has local factor \(1+O_B(1/p)\) for \(p\le T\),
using \(p^{2/D}\le e^2\) and geometric tails (take \(D\)
large). Mertens proves (15). For physical estimates and
main terms we may thus truncate
\[
             H,K\le R_0=\exp(X^\kappa),\qquad
          \kappa=\epsilon/8,\quad \theta=\epsilon/4 ,           \tag{16}
\]
at a cost smaller than \(n\exp(-cX^{\kappa/2})\).
We justify this assertion along with the line estimates.

As in Note 55 Section 2, conditions \(h\mid n\),
\((rs,m)=1\) are necessary for a physical pair:
any offending prime of \(rs\) is at most \(T<U\).
If \(rsm\) is odd the equation \(ryp+svl=m\)
is impossible by parity. When \((y,v)=1\), the sum of
\(\log p\log l\) on the line is bounded by
\[
                          \ll n C_{H,K}(n)/(yv).                \tag{17}
\]
In fact \(ry,sv\) are coprime. The progression has length
at most \(n/([H,K]yv)=nh/(ab)\), a quantity \(\gg n^{.30}\)
also in the slightly enlarged label ranges used below.
Sieve the two linear forms as in Note 55 (9). The loss in
the ordinary two-root product at primes dividing \(rsm\)
is exactly covered by \(\mathfrak S(rsm)\), within an
absolute factor; any additional primes dividing \(yv\)
are greater than \(Z\) and cost at most
\(\exp(O(L/Z))\). This proves (17) uniformly in \(H,K\).

For \(t=(y,v)>1\), necessarily \(t\mid n\), and without
sieving the line bound is \(O(nL^2t/([H,K]yv))\). For
weights bounded by \(\tau(H)\tau(y)\) and \(\tau(K)\tau(v)\)
respectively, the total is \(O(n L^{C_1} e^{-W})\).
Indeed sum \(y,v\) over multiples of \(t\), use
\(\tau(tj)\le\tau(t)\tau(j)\), (15), and
\(\sum_{t\mid n,\ t>1,\ P^-(t)>Z}\tau(t)^2/t\ll L e^{-W}\)
by Euler products. The same unsieved bound with \(t=1\)
and (15) proves the truncation in (16), since the tail
gains \(\exp(-X^\kappa/D)\). In (4) the tail is also
admissible: \(\mathfrak S(rsm)\ll1+\log\log(3nHK)\)
and \(J_{\operatorname{rad}H}\le\tau(H)\log H\).
On the truncated range \(\mathfrak S(rsm)\ll\log L\).

The signed comparison of Note 53 Theorem 1, used with the
primes through \(Z\) and \(\rho=1-\epsilon\), gives
\[
 \sum_{H,K}\sup_{\mathcal B}|D^R_{H,K}(\mathcal B)-
                         P_{H,K}(\mathcal B)|
       \ll n\exp(-c L^\epsilon),\qquad R=\Lambda,V .             \tag{18}
\]
Indeed combine cells of that theorem over their recorded
gcd, and split (1) into two intervals of log ratio.

On the truncated range put \(g=\operatorname{rad}H\).
With \(y\) rough as in (2),
\[
 \alpha(Hy)=-\sum_{\substack{dj=y\\U/g<d\le U}}
                    \mu(d)b_g(\log(U/d)),\qquad
 A_g(y)=\sum_{\substack{dj=y\\U/g<d\le U}}
                         |b_g(\log(U/d))| .                     \tag{19}
\]
Thus \(|\alpha(Hy)|\le A_g(y)\le\tau(H)\tau(y)\).
On \(Y\le y<2Y,\ n^{.23}\le Y\le n^{.35}\), we have
for every fixed \(B>0\)
\[
       \sum_{P^-(y)>Z} A_g(y)
       \ll_B\frac{Y}{W^2}
                  (J_g+\tau(H)^2(1+\log H)L^{-B}).              \tag{20}
\]
In (20) and similar dyad sums the indicated bounds on \(y\)
are understood. For each rough \(d\) count rough \(j\)
by \(O(Y/(dW))\). Then use Note 54 (9) and partial summation
on the \(O(\tau(H))\) constant pieces of the weight on \(d\).
Both \(\log d\) and \(\log j\) are comparable with \(L\).
The error in a rough harmonic interval sum is
\(O_B((1+\log H)L^{-B-2})\), uniformly even in short
intervals, by the same summation. The continuous integral
of the weight is exactly \(J_g\) on log scale. This proves
(20). Summing (17), (20) over \(O(L^2)\) pairs of dyads
and using (15) to absorb errors now yields (5), by (18)
and (9).

## 4. Replacing absolute values in the larger-cutoff range

In the range \(W\ge L^{\alpha_2+\epsilon}\) there exist
\(c_2>0\) and an absolute fixed power \(B\) such that
\[
 \sum_{P^-(y)>Z}
   \big(A_g(y)-|\alpha(Hy)|\big)
   \ll\frac{Y}{W^2} L^{-c_2}
                   \big(\tau(H)(1+\log H)\big)^B               \tag{21}
\]
on the same dyads. This quantitative version permits the
number of small-prime profiles to grow.

Nonsquarefree \(y\) cost \(O(Y L^C\tau(H)e^{-W/2})\)
by counting large prime squares and using Cauchy with
a divisor moment. For squarefree \(y\), a unique pair
\((d,j)\) in (19) gives equality. Partition \(\log d\)
into \(O(1+\log H)\) intervals of length at most one and
use a bounded number of unit log intervals for \(\log j\)
at each \(\log d\) interval, with products of the side
upper endpoints \(O(Y)\). Fix
\[
          2(1-\alpha_2-\epsilon)<b<1/\log2 .
\]
Pairs with \(\Omega(dj)> b\log L\) have total count per
box \(O((Y/W^2)L^{-c_2})\), by Note 54 (11) with weight
\(u^{\Omega}\) at some fixed \(u>1\) sufficiently close
to one: the net exponent
\(2(1-\alpha_2-\epsilon)(u-1)-b\log u\) is negative.
Here \(\Omega\) counts prime factors with multiplicity.

At smaller counts, distinct representations cannot be
permutations because \(j\) is always much larger than \(d\).
Thus every array exhibiting the equality \(dj=d'j'\)
has connected support on the two row and two column
vertices. Use Note 54 (17) at \(r=s=k=2\), with the
specified row and column boxes, to bound the number of
equalities weighted by \(2^{-\Omega(y)}\) by
\[
                    \ll \frac{Y}{W^2 L}(1+\log L)^4.
\]
Removing the weight costs \(L^{b\log2}\), leaving a power
saving. Sum over ordered pairs of boxes and use
\(|b_g|\le\tau(H)\). This proves (21), reducing \(c_2\)
if necessary. Combining (17), (20), (21) and (15), replacing
both absolute values in the sum of the two signs by the
proxies costs \(O(nL^2 L^{-c_3}/W^4)\) for some \(c_3>0\),
even summed over cells with a supremum over gates. The
difference of the two signs uses (19) without replacement.

## 5. Averaging over targets with growing profiles

It remains to establish (6) and to evaluate the proxy for (7).
We use the argument of Note 55 Sections 4–6 with the following
uniform estimates. They are needed because neither the fixed
support nor the equality of the two radicals from that note
is assumed here. Put
\[
      \eta_0=\exp(-X^\kappa),\qquad K_0=\exp(X^\theta),
           \qquad M=\lfloor X^\theta\rfloor .
\]
We may use this same fine grid for both computations: there is
no auxiliary count of the large prime factors of the cofactor
in our proxy.

Freeze \(\log U,W\) to spacing \(\eta_0\), and partition
\(\log a,\log b\) at that spacing into half-open rectangles.
For (1) and a further gate keep only complete rectangles;
their area differs from \(\mathcal A_n(\mathcal B)\) by
\(O(L\eta_0)\). The omitted strips have log width
\(O(\eta_0)\) in one coordinate or the log ratio. No freezing
of \(T\) is necessary: all integers \(H,K\le R_0\) are allowed
in the union bound, then we keep the required ones for the
given \(T\). The total number of frozen choices and rectangles
is \(\exp(O(X^\kappa))\).

To verify that freezing is harmless, write
\(B_H=\tau(H)(1+\log H)\). A change of \(\log U\) affects
\(O(\tau(H))\) strips for \(d\) of log width \(O(\eta_0)\)
in (19), with \(d\gg U/H\); bounding \(j\) trivially gives
total weight \(O(Y B_H^2(\eta_0+H/U))\) on a \(y\)-dyad.
A change of \(W\) needs a prime in the endpoint strip for
\(Z\), whose reciprocal sum is \(O(\eta_0+1/Z)\) by counting
all integers. Cauchy gives error
\(O(Y X^{3/2}B_H(\eta_0+1/Z)^{1/2})\). On a label boundary
strip, count \(j\) for each \(d\) to obtain
\(O(B_H(\eta_0Y+U))\); for a sloping boundary fix the other
label first. Use the unsieved line bound for coprime \(y,v\)
and the common-divisor bound of Section 3 at the smaller
roughness cutoff. With (15) these costs total
\(O(n\exp(-cX^\kappa))\), taken once, not per rectangle.
We may raise the lower prime cut to \(N^{.3}\): the cost
is \(O(N^{.66+o(1)})\) even with the divisor weights, by
choosing the small prime and its label first and factoring
the positive remainder. Complete rectangles remain in
\(n^{.24}\le a,b\le n^{.35}\).

For a frozen cell and first interval \(A_0<Hy\le A_1\)
of log width \(\eta_0\), take the first exponential sum
in Note 55 (16):
\[
 S_1(\xi)=\sum_{A_0<Hy\le A_1} C(y)
      \sum_{N^{.3}<p\le2N/A_0\ {\rm prime}}\log p\, e(ryp\xi),
 \quad
 C(y)=\sum_{\substack{dj=y,\ U/g<d\le U\\ P^-(dj)>Z}}w(d).
\]
Use frozen values, \(g=\operatorname{rad}H\), and
\(w(d)=-\mu(d)b_g(\log(U/d))\) or \(|b_g(\log(U/d))|\).
The second side uses \(K,s,\operatorname{rad}K\).
For \(h\mid n\), integrate \(S_1S_2 e(-m\xi)\) on the
circle; otherwise the physical count is zero. The sums
are independent of \(m\) for each frozen choice.

On the complement of the reduced arcs \(u/q+\beta\) with
\(q\le K_0,\ |\beta|\le2K_0/N\), the bounds of Note 55 (17)
become
\[
    |S_1|\ll N e^{O(X^\kappa)}K_0^{-1/2},\qquad
    \int_{\mathbb T}|S_2|^2\ll N e^{O(X^\kappa)} .
\]
Indeed the coefficient at a fixed \(a/h=ry\) costs at most
\(\tau(H)\tau(y)\), so the same Cauchy and Dirichlet spacing
estimate on integer differences through \(2A_0\) applies.
At a given product frequency \(x\ll N\) the coefficient
is bounded by \(X\tau(K)\tau(x)^2\) on the second side.
Bessel and the union bound therefore leave at most
\(O(N K_0^{-1/2})\) exceptional targets for minor-integral
errors \(>N K_0^{-1/8}\): for each cell \(n\mapsto m\)
on its multiples of \(h\) is injective.

On the arcs expand only the roughness of \(j\), with
coefficients \(\mu(t)\) for \(t\mid\prod_{p\le Z}p\).
Truncate at \(\omega(t)\le M\). Here \(t\le N^{o(1)}\)
since \(MW=o(X)\). For \(q'=q/(q,r)\) we have \(q'<Z\)
and
\[
 \sum_{\substack{t\mid\prod_{p\le Z}p\\q'\mid t}}\frac{\mu(t)}t
       =\frac{\mu(q')}{\varphi(q')}\pi_Z,\qquad
 \sum_{\substack{t\mid\prod_{p\le Z}p,\ q'\mid t\\\omega(t)>M}}\frac1t
       \ll 2^{-M} X^C 4^{\omega(q')}/q'.
\]
If \(q'\) is not squarefree both sums vanish. The integrated
product error of the truncation is
\(O(N e^{O(X^\kappa)}2^{-M/3})\) by Note 55 (19)–(20):
the coefficient error has \(\ell^1\) norm
\(O(N X^C\tau(H)2^{-M})\) by the tail at one and counting
multiples in \(j\), and the fourth powers of the coefficients
sum to \(O(N X^C\tau(H)^4)\) by the divisor bound.
Interpolate and use Parseval. For each \(d,t,p\), the
multiple sum in \(j\) costs \(O(q(1+K_0))\) beyond its
integral main term with factor \({\bf1}_{q'\mid t}/t\),
since \(d,p\) are coprime to \(q\). As in that note, the
total pointwise error is \(O(N^{.84})\), since
\(d\ll N^{1/16},p\ll N^{.76}\), and its integrated product
cost \(O(N^{.9})\). Extending the model back to all \(t\)
costs \(O(N e^{O(X^\kappa)}2^{-M})\) in the product integral
by the second displayed bound, \(1/(rq')\le1/q\) and
\(\sum_{q\le K_0}16^{\omega(q)}/q\ll X^C\).
In particular neither truncation cost must be multiplied
by the number of arcs.

The resulting first model is
\[
 \frac{\mu(q')}{r\varphi(q')} B_1 V_1(\beta),\qquad
 B_1=\pi_Z\sum_{\substack{U/g<d\le U\\ P^-(d)>Z}}\frac{w(d)}d,
 \qquad V_1(\beta)=\sum_{N^{.3}<p\le2N/A_0\ {\rm prime}}
        \frac{\log p}{p}\int_{A_0p/h}^{A_1p/h}e(x\beta)\,dx .
\]
It satisfies \(|V_1|\ll X\min(N,1/|\beta|)\). We have
\[
 B_1=\begin{cases}
       O(e^{-cX^\theta})&\text{signed},\\
       \pi_Z^2 J_g+O(e^{-cX^\theta})&\text{proxy}.
      \end{cases}                                               \tag{22}
\]
For the first bound use Note 55 (22) on the
\(O(\tau(H))\) pieces. In its convolution with the smooth
indicator, the endpoints \(d\gg U/H\) still have
\(\log(d/\sqrt U)\gg X\). The classical Möbius bound and
the smooth Rankin tail at \(1/W\) thus give the result,
absorbing factors \(e^{O(X^\kappa)}\). For the second
bound use inclusion-exclusion for rough \(d\) at consecutive
degrees \(M,M+1\). The harmonic tail is \(O(X^C2^{-M})\)
as above, and the total counting error is \(N^{o(1)}\)
before partial summation at endpoints \(\gg U/H\).
This proves (22) after summing the constant pieces.
In the proxy main term we may keep frozen \(\pi_Z\) until
restoring the area: the change on unfreezing is
\(O(\eta_0+1/Z)\), to be charged once with the area weights.

Finally Note 55 (24)–(26) give the real integral
\(m\eta_0^2+O(N e^{-c\sqrt X})\) and the local series
\[
     \sum_{q\le K_0}\frac{c_q(r)c_q(s)c_q(m)}{\varphi(q)^2},
     \qquad c_q(x)=\sum_{u\bmod q}^{*} e(ux/q).
\]
Indeed the convolution densities are
\(\eta_0+O(e^{-c\sqrt X})\) on \([N^{.90},m]\)
by partial summation over primes with endpoints
\(hx/A_1,hx/A_0\) for the first density. The middle range
is nonempty since \(h\le R_0\); the end intervals cost
\(O(N^{.90}X^2)\). For squarefree \(q\),
\(|c_q(r)c_q(s)|\le rs\le e^{2X^\kappa}\);
other moduli vanish since \((r,s)=1\). Thus extending
the real integral costs \(O(N e^{O(X^\kappa)}/K_0)\).
The mean absolute series tail over \(m\le2N\) is
\(O(e^{2X^\kappa}K_0^{-1+o(1)})\) by
\(|c_q(m)|\le\sum_{d\mid(q,m)}d\). Markov and the same
union bound permit extension with error \(O(K_0^{-1/3})\)
outside \(O(N e^{-cX^\theta})\) targets.
The completed product is \([H,K] C_{H,K}(n)\) by (4).

The rectangle main term is therefore
\(n\eta_0^2 C_{H,K}(n) B_1 B_2\), as \(m/(rs)=n/[H,K]\).
All the per-rectangle errors just obtained remain
\(O(n e^{-cX^\theta})\) in total because \(\theta>\kappa\).
Restore the area, the frozen prime endpoint and the discarded
large profiles by (15)–(16), at total cost
\(O(n e^{-cX^{\kappa/2}})\). These estimates permit independent
gates: for each cell every complete-rectangle sum is bounded
in error by the sum of the absolute rectangle errors, whereas
the strip estimate is uniform in their boundaries. Equation
(22) and (18) give (6); combining the proxy calculation with
(21) and halving the sum and difference gives (7).
Mertens and (9) yield (8). This finishes the proof.

## Inputs and distinctions

* Note 53, *Exact small-prime profiles inside the B22 deep sums*,
  Theorem 1, SHA-256
  0c361573ada7d91c076918c7cc2805c65675950439e53456ceb597add253b3ff.
  Its profile comparison permits the signed conclusions about
  the original deep quantities.
* Note 54, *The information in an integer product*, (9), (11)
  and (17), SHA-256
  d2e9810dcdb0b95eed8288b398e29880cb876c8a60034bdee4a4eaaf21e3380e.
  The released version enlarges an abstract dyadic endpoint to
  \(8L\); the boxes in Section 4 here have logs below \(L\).
* Note 55, *Opposite signs at the absolute-mass endpoint of B22*,
  Sections 2, 4–7, SHA-256
  0111878c67202c8c6f8944c3f35e816b34fffbb005cd612063108eec3ffdce46.
  The theorem there treats one fixed common radical and a
  different absolute threshold; it does not imply the growing
  weighted sum in (9) by a fixed-parameter limit.
* Note 56, *The critical log-log factor for sharp Möbius divisor
  sums*, Theorem 2 at \(s=2\), SHA-256
  540b1232bb864ee5b9c98c9fb1df6a4003d52a17439a57687c2c52ccb5410005.
  The first moment in (13) instead uses [A] W. Aquila,
  [Fractional moments of the sharp Möbius divisor sum on integers
  and reflected primes](https://hexagonmath.org/pdf/2611.01098v1),
  v1. The critical order of Note 56 is not assumed for that
  first moment.
* The [balanced proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794)
  and [separated split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)
  are prior project work. The absolute estimate in this note
  distinguishes the signs only in the physical equation (3).
  It does not establish all-target cancellation in (6), full
  B22, or the binary Goldbach conjecture. No Lean proof is
  claimed.

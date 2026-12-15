# Four exponents for localized oscillations on divisors

**Research note 59.** 15 December 2026 UTC. AI-assisted paper
draft. We determine, up to factors \((\log X)^{o(1)}\), all
weighted real moments of order at least two of the signed
Hooley function, including the dependence on the allowed
interval length. The weights may distinguish the prime
values of a Dirichlet character, and the formula also covers
the Möbius function. In the real-character conjecture of
de la Bretèche and Tenenbaum the large-parameter upper power
is valid, with a sharp threshold for uniform optimality.
The suggested optimality of the earlier bound near order two
fails on its growing branch. A separate Fourier smoothing
calculation gives an additional check on the different
length dependence in the Möbius case.

## 1. The four powers

For a complex multiplicative \(f\) with \(|f|\le1\) put
\[
 \Delta_V(n,f)=\sup_{\substack{u\in\mathbb R\\0\le v\le V}}
       \left|\sum_{\substack{a\mid n\\u<\log a\le u+v}} f(a)\right|.
\]
Take \(f(1)=1\). Apart from a fixed finite set of primes,
let \(f(p)\) belong to a fixed finite subset \(\Theta\)
of the unit circle. Let \(g\) be nonnegative multiplicative
with \(g(1)=1,\ g(p)\ll1,\ g(n)\ll_\epsilon n^\epsilon\)
for every \(\epsilon>0\). Suppose that for each
\(\theta\in\Theta\), with \(c,\kappa>0\) fixed,
\[
   \sum_{\substack{p\le x\\f(p)=\theta}}g(p)
     =y_\theta\operatorname{li}(x)+
                O\left(x e^{-c(\log x)^\kappa}\right),\qquad
      y_\theta\ge0,\qquad y=\sum_\theta y_\theta>0 .             \tag{1}
\]
These hypotheses include those of [B, Theorems 1.1, 1.3] for
real nonprincipal characters and for \(\mu\), and the character
classes of [L], allowing also zero densities.

Fix real \(s=2t\ge2\) and put
\[
 \begin{split}
  \rho&=2^t,\qquad C_s=\frac{\Gamma(1+s)}{\Gamma(1+s/2)^2},
            \qquad W=\sum_\theta y_\theta|1+\theta|^s,\\
  M&=\max\{y,\ \rho y-t,\ C_s y-s+1,\ W-s\},\\
  D&=\log X,\qquad U=\min(V,D),\\
  B(X,V)&=X D^{M-1} U^{(W-M)_+},\qquad a_+=\max(a,0).
 \end{split}                                                     \tag{2}
\]

**Theorem 1.** For large \(X\), uniformly for \(V\ge1\),
\[
 B(X,V)\ll \sum_{n\le X}\mu^2(n)g(n)\Delta_V(n,f)^s
      \le \sum_{n\le X} g(n)\Delta_V(n,f)^s
      \ll B(X,V)\exp(C\sqrt{\log D\log\log D}).                  \tag{3}
\]
If \(M>y\), the last exponential may be replaced by
\(\exp(C\sqrt{\log D})\). Constants may depend on the fixed
parameters including \(s,f,g\), not on \(V,X\).

The four terms in \(M\) come from an isolated divisor, a
quadratic frequency integral over a band, the same integral
on narrowly concentrated frequencies, and the value at
frequency zero. At a smoothing width \(h\ge1\), the scale
on the harmonic side is \(h^W(D/h)^M\). Maximizing this for
\(1\le h\le U\) gives the length dependence in (3).

**A real-character consequence.** Let \(f=\chi\) be a
real nonprincipal Dirichlet character, and let \(z\) denote
the coefficient of \(\operatorname{li}(x)\) for the
\(\chi(p)g(p)\) sum as in [B, (1.4)]. Then
\(y_\pm=(y\pm z)/2\) and \(W=2^{2t-1}(y+z)\).
Take \(V=1\). With \(A=2^{2t-1}\) and \(t>1\), put
\[
 y_0(t)=\frac{t}{A-1},\qquad
 y_1(t)=\max\left\{2y_0(t),\frac{t}{A-2^t},
                                  \frac{1}{A-C_{2t}}\right\}.   \tag{4}
\]
The denominators are positive: \(C_{2t}\) is the circle
mean of \(|1+e^{iu}|^{2t}\), strictly less than \(A\)
by retaining one square and bounding the other power by
\(4^{t-1}\). In particular \(y_1\) is continuous and equals
\(2y_0\) for all sufficiently large \(t\), by Stirling's
formula.

* For \(z\le0\), \(y\ge y_1(t)\), the upper exponent in
  [B, (1.6)] holds up to \(D^{o(1)}\) for every such real
  \(t\). In fact \(M\le Ay-2t\) by (4). For \(y>y_1\)
  we get also the specified exponential loss of (1.6):
  if \(M=y\) absorb our larger loss in the strict gap.
  For \(z=0\) equality \(M=Ay-2t\) holds precisely when
  \(y\ge y_1\). Thus the power is optimal for the class
  \(z\le0\), not necessarily for each negatively biased
  weight. The class includes \(g(n)=\mu^2(n)y^{\omega(n)}\)
  with \(z=0\).
* For \(y>y_0(t)\) the upper power of [B, (1.5)] is not
  optimal, even for \(t\) arbitrarily close to 1 from above.
  Indeed (1.5) has exponent \(Ay-t-1\) here and assumes
  \(z\le 1/A\). Every term in \(M\) is strictly less than
  \(Ay-t\): for the last use \(W-2t\le Ay+1-2t\), and
  for the third use \(C_{2t}<A\). For \(y\le y_0\) under
  (1.5) its exponent \(y-1\) is optimal by the isolated
  divisor bound.

This addresses the two assertions about log powers on p. 4
of the corrected author copy of [B]. We interpret optimality
of an upper bound on a class as attainment within that class.
For a fixed negatively biased weight the distinction matters:
the proposed extension of [B, (1.10)] mentioned after
Theorem 1.2 cannot hold in full generality. For example take
\(g\) supported on squarefree integers whose primes all have
\(\chi(p)=-1\), with \(g(p)=2\) there. Then \(y=1,z=-1\)
and \(\chi=\mu\) on the relevant divisors. Already at \(t=3\)
the proposed extension would give exponent 25, whereas
[B, Theorem 1.3] for \(\mu\) gives at most 16. This does
not concern the actual Theorem 1.2, whose lower bound for
the balanced prime weights supplies three of our four terms.

**Möbius and moving lengths.** For \(f=\mu\) one has \(W=0\);
there is **no** increase in the leading log power from allowing
all lengths, even up to \(\log X\). In particular for \(y=1\)
the exponent \(M-1\) equals
\[
                \max\{2^t-t-1,\ C_{2t}-2t\}\qquad(t\ge1).
\]
For \(t>1\) this agrees with the two powers of the fixed
cutoff in Note 58, but (3) does not give the secondary
factor there. Section 6 discusses a conflicting lower bound
for moving lengths in [L] and [T].

## 2. Reduction to squarefree harmonic sums

We work outside the finite exceptional prime set. For
squarefree \(n\) on the remaining primes write
\[
 w(n)=\prod_{p\mid n}w_p,\qquad w_p=\frac{g(p)}p,\qquad
        \mathcal N(v)=\{n:\log p\le v\text{ for all }p\mid n\},
\]
where \(\mathcal N(v)\) here and below consists only of
these squarefree lists, including 1. A sum over this set does
not impose \(n\le e^v\). By partial summation in (1),
\[
  \sum_{\log p\le v,\ f(p)=\theta}w_p
       =y_\theta\log v+O(1),\qquad
      \sum_{\log p\le v} w_p\log p\ll v\quad(v\ge1).             \tag{5}
\]
For upper bounds, multiplying \(w(n)\) by \(n^{1/v}\)
on \(\mathcal N(v)\) is an allowed inflation: it changes
all prime masses by bounded factors with total absolute
difference \(O(1)\), by (5). More generally we allow
nonnegative weights \(w'_p\ll1/p\) with
\(\sum|w'_p-w_p|\ll1\) in the frequency estimates.

To pass to the upper bound in (3), use
\(\Delta_V(mp^a,f)\le(a+1)\Delta_V(m,f)\) for \(p\nmid m\).
On \(\sqrt X<n\le X\) insert \(2\log n/D\) and split
\(\log n\) over the exact prime powers. We have
\[
      \sum_{p^a\le x}g(p^a)(a+1)^s\log(p^a)\ll x
\]
by Chebyshev for the primes and the growth condition for
\(a\ge2\). This gives an upper bound
\[
    \ll \frac XD\sum_{m\le X}\frac{g(m)}m\Delta_V(m,f)^s .
\]
The smaller \(n\) cost \(X^{1/2+o(1)}\). Strip the prime
powers of exponent at least two and the exceptional primes
at bounded Euler cost, since
\(\sum_{p,a\ge2}g(p^a)(a+1)^s/p^a<\infty\).
It therefore suffices to bound
\[
      \sum_{\substack{n\in\mathcal N(D)\\n\le X}}
                                     w(n)\Delta_V(n,f)^s.       \tag{6}
\]
In the convergent sum just used, \(p\) is prime and the
exponent \(a\) ranges from 2 upwards.

Conversely for \(n\le X^{1/5}\) in \(\mathcal N(D)\)
adjoin a prime \(X/(2n)<p\le X/n\). The representations
are unique. Every interval of length at most \(D/100\)
which meets the original divisor logs misses those arising
from \(p\). Summing \(g(p)\) by (1) gives at least a
constant times \(X/(nD)\). Thus a lower bound for (6) on
\(n\le X^{1/5}\), using lengths at most
\(\min(U,D/100)\), gives \(X/D\) times that bound on the
squarefree arithmetic side.

## 3. Frequency energy with prime phases

Fix a smooth compactly supported \(\psi\) and write
\[
 F_{n,h}(x)=\sum_{a\mid n} f(a)\psi((x-\log a)/h),\qquad
 E_{n,h}=\|F_{n,h}\|_2+h\|F'_{n,h}\|_2,\qquad H=\max(1,h).
\]
For any fixed \(B>0\), uniformly for
\(D^{-B}\le h\le v\le D,\ v\ge H\), we prove
\[
   \sum_{n\in\mathcal N(v)} w(n) E_{n,h}^s
        \ll (\log D)^C h^t H^W (v/H)^{M+t}.                     \tag{7}
\]
This holds also for the inflations in Section 2. We give
the proof to account for arbitrary weights and phases.
It extends the frequency argument of Note 58, Sections 2–4.

Take \(I=[1,3/2]\) and a frequency scale \(\beta>0\).
Use the high primes \(A<\log p\le v\), with
\[
      A=\max\{1/\beta,C_0(1+\log(1+\beta))^{2/\kappa}\}.
\]
For \(A<v\), select these primes independently with odds
\(\rho w_p\), using the inflated weights instead if required.
For each selected prime use the factor
\(L_\theta(u)=1+\Re(\theta e^{iu})\), \(\theta=f(p)\),
and let \(Z(x)\) be their product at \(u=\beta x\log p\).
Write \(R=v/A\) and
\[
   d_b=\rho y\left(\frac1{2\pi}\int_{-\pi}^{\pi}
                     (1+\cos u)^bdu-1\right).
\]
We have \(d_1=0,\ d_t=y(C_s-\rho)\). Uniformly on \(I\)
for each of the fixed powers \(b\ge1\) used below,
\[
 \begin{split}
 \mathbb E Z(x)^b &\asymp R^{d_b},\\
 \mathbb E[Z(x)^b Z(x')]&\ll R^{d_b}
  \max\{1,\min(R,1/(\beta A|x-x'|))\}^{d_{b+1}-d_b}.             \tag{8}
 \end{split}
\]
Indeed the logarithm of the expectation is
\(\rho\sum w_p(F_p-1)+O(1)\) for the corresponding local
factor \(F_p\), by boundedness and \(\sum p^{-2}<\infty\).
Remove any inflations here. In each phase class replace the
sum by the integral in \(u=\log p\) with weight
\(y_\theta du/u\). Partial summation in (1) on each block
\([a,2a]\) costs
\(O((1+\beta)(1+a)^2\exp(-c'a^\kappa))\), summable from
\(A\) on. Expand the resulting periodic \(L_\theta^b\)
in its absolutely summable Fourier series, using bounded
second derivatives. The terms involving frequencies
\(j x\pm x'\) with \(|j|\ge2\) contribute \(O(1)\) by
integration by parts, since \(|j x\pm x'|\ge1/2\).
The zero frequency gives \(d_b\log R\). The resonant pair
at \(\pm(x-x')\) is independent of the phase, which cancels
in the two opposite first harmonics. Its cosine coefficient
is \(d_{b+1}-d_b>0\), by setting \(x=x'\). The cosine
integral is the logarithm of the displayed factor up to
\(O(1)\); all other nonconstant frequencies are harmless.
This proves (8). The same statements hold for negative
frequencies by conjugating every phase.

We need the following band estimate, with the sum over
the high-prime lists alone:
\[
 \sum_n w(n)
  \left(\int_I\prod_{p\mid n}|1+f(p)e^{i\beta x\log p}|^2dx\right)^t
                    \ll (1+\log R) R^{M+t}.                    \tag{9}
\]
The left side is the \(t\)-th moment of \(\int_I Z\)
times the normalizer \(\prod(1+\rho w_p)\asymp R^{\rho y}\).
For \(t=1\) apply (8). For \(1<t\le2\), anchor one
factor at \(x\) and split the remaining integral into
shells \(r/2<|x-x'|\le r\), \(r=2^{-j}, j\ge0\), before
taking the subadditive power \(t-1\). Split the product
at log size \(1/(\beta r)\), clipped to \([A,v]\).
For the lower primes the expectation of \(Z_l(x)\) times
\(\sup_{\rm shell} Z_l(x')^{t-1}\) is
\(O(\min(R,1/r)^{d_t})\). In fact for each selected prime
replace \(L=L_\theta(\beta x\log p)\) by \(L+\beta r\log p\)
in the \(t-1\) power. The local change after multiplication
by \(L\) is \(O(\beta r\log p)\) by concavity, summable
with weights \(w_p\) on this range. For the higher primes
use Jensen with weight \(Z_h(x)\) and (8) at \(b=1\).
Their two-point expectation is bounded on the shell,
so the cost is \(O(r^{t-1})\). Thus the moment is bounded by
\[
  \ll\sum_r r^{t-1}\min(R,1/r)^{d_t}
         \ll (1+\log R)\max(1,R^{d_t-t+1}).
\]
Multiplying by the normalizer gives (9).

For \(t\ge2\) use
\[
   \left(\int_I Z\right)^t\ll_t
      \iint_{I^2}Z(x)^{t-1}Z(x')|x-x'|^{t-2}dx\,dx'.
\]
On the middle half by mass, in an interval of length \(r\),
apply Jensen to the \(t-1\) power. For every such \(x\)
an outer quartile is at distance at least \(r/2\).
This proves the inequality, with the zero case immediate.
Integrating (8) now bounds the moment by
\((1+\log R)\max(R^{d_{t-1}},R^{d_t-t+1})\) up to a
constant. If the first term dominates, then
\[
   d_t-d_{t-1}=y(2-2/t) C_{s-2}\le t-1,\qquad
   \rho y+d_{t-1}=2y C_{s-2}\le t .
\]
Otherwise the exponent including the normalizer is
\(C_s y-t+1\le M+t\). This proves (9) for all \(t\ge1\).

Apply Plancherel in bands \(\xi=\pm\beta x,\ x\in I\)
with \(\beta=(3/2)^j,\ j\in\mathbb Z\), and Minkowski with
power \(t\) over lists. Each band in the squared energy
is bounded by \(O_N(h^2\beta(1+h\beta)^{-N})\) times
the integral in (9), now including all primes up to log
size \(v\). The primes with log at most \(1/\beta\) may
be taken outside at their individual suprema. Their Euler
cost after taking the \(t\)-power is
\[
         \ll \max(1,\min(v,1/\beta))^W ,
\]
since \(|1+\theta e^{iu}|^s\) differs from
\(|1+\theta|^s\) by \(O(|u|)\), and (5) applies.
Intervening primes up to log size \(A\) cost at most
\(O((1+\log(1+\beta))^C)\) using the trivial factor bound
and (5). The high primes cost (9), with \(R=1\) if absent.

For \(\beta\le1/v\) the resulting bounds sum geometrically,
after taking roots, with moment cost \(O(h^s v^{W-t})\).
For \(1/v<\beta\le1\) the moment cost of a block, apart
from logarithmic factors, is bounded by
\[
          h^s\beta^{t-W}(v\beta)^{M+t}(1+h\beta)^{-Nt}.
\]
The undamped power of \(\beta\) is nonnegative since
\(M+s\ge W\). Thus it suffices to evaluate at \(1/H\)
with a fixed power of \(\log D\) lost. This also dominates
the first range, as \(h\le H\). For \(\beta>1\) sum
\((h^2\beta)^t(1+h\beta)^{-Nt}v^{M+t}\) with the indicated
logarithmic costs, taking \(N\) large: the largest scale
is of order \(1/h\) if \(h<1\), and decay at 1 suffices
otherwise. As \(\log^+(1/h)\ll_B\log D\), this proves (7).

## 4. Passing to a supremum without losing a fixed log power

For \(D^{-B}\le h\le D\) define
\[
 \mathcal E(D)=
 \begin{cases}
     \exp(C\sqrt{\log D})&M>y,\\
     \exp(C\sqrt{\log D\log\log D})&M=y.
 \end{cases}
\]
The constant can increase from line to line. We claim
\[
  \sum_{n\in\mathcal N(D)}w(n)\|F_{n,h}\|_\infty^s
                \ll \mathcal E(D) H^W(D/H)^M.                  \tag{10}
\]
The main point is to keep the power \(s\) on the lists while
using a much higher power in the position variable.

Let \(k\ge\max(4,2s)\) be an integer to be chosen,
\(r=s/k\). Write \(F=F_{n,h}\),
\(T_n=\int_{\mathbb R}|F(x)|^k dx\), and
\[
          S(v)=h^{-r}\sum_{n\in\mathcal N(v)}w(n) T_n^r .
\]
For the initial size \(v_0=C_1\max(H,\log(2+1/h))\)
with a sufficiently large absolute \(C_1\), we have
\[
                  S(\min(v_0,D))\ll (\log D)^C H^W              \tag{11}
\]
uniformly in \(k\). For \(h<1\) use
\(h^{-r}T_n^r\ll2^{s\omega(n)}\) by the triangle inequality,
then (5) at \(v_0\ll_B 1+\log D\). For \(h\ge1\) use
\(h^{-r}T_n^r\ll (1+(\log n)/h)^r\|F\|_\infty^s\).
The polynomial factor is absorbed by an inflation \(n^{1/h}\)
of bounded Euler cost up to \(C_1 h\). Fourier inversion
and Minkowski for the weighted \(s\)-norm of the supremum
now suffice: at each frequency \(\xi/h\) the product
\(\prod_{p\mid n}|1+f(p)e^{i\xi\log p/h}|\) has \(s\)-power
sum at most \(O(h^W(2+|\xi|)^C)\), by (5) and the same
Lipschitz estimate as in Section 3 up to log size
\(h/(1+|\xi|)\), then the constant bound above. Use rapid
decay of \(\widehat\psi(\xi)\). This proves (11).

Add the primes in order. For \(p\nmid n\),
\(F_{np,h}(x)=F(x)+f(p)F(x-\log p)\). Thus
\[
 \begin{split}
   T_{np}^r&\le 2^r T_n^r+C_s' Z_{n,p}^r,\\
   Z_{n,p}&=\int |F(x)|^{k-1}
             (|F(x-\log p)|+|F(x+\log p)|)\,dx .
 \end{split}                                                     \tag{12}
\]
Indeed the mixed terms before raising to \(r\) cost at
most \(2^k Z_{n,p}\), by expanding the sum of moduli
and bounding each mixed monomial by the two extreme ones.
Subadditivity gives \(C_s'=2^s\), independent of \(k\).
The homogeneous multiplier at this prime is \(1+2^r w_p\).

Group the positive mixed terms into blocks
\(v<\log p\le v'=\min(2v,D)\) starting at \(v=v_0\).
After using (12) we may enlarge the earlier lists to all
of \(\mathcal N(v')\), even allowing \(p\mid n\) in the
upper bound \(Z_{n,p}\). For fixed \(n\) Jensen gives
\[
       \sum_{p\ {\rm in\ block}}w_p Z_{n,p}^r
                 \ll\left(\sum_{p\ {\rm in\ block}}w_p Z_{n,p}\right)^r ,
\]
since the block mass is bounded. On this log range the
prime mass on each cell of length \(\ell=\min(h,1)\)
is \(O(\ell/v)\), by \(w_p\ll 1/p\), Brun–Titchmarsh
and \(v\ge v_0\), which ensures the log of the physical
interval length is \(\gg v\). At a clipped endpoint use
the full cell. Bounding the supremum by the mean plus
the integral of the absolute derivative gives
\[
 \sum_{p\ {\rm in\ block}}w_p |F(x\pm\log p)|
            \ll v^{-1}(\|F\|_1+h\|F'\|_1).
\]
The support has length \(O(h+\log n)\), so by Cauchy and
interpolation between the \(k\)-th and second powers,
\[
     \sum_{p\ {\rm in\ block}}w_p Z_{n,p}
       \ll v^{-1/2}(1+(\log n)/v)^{1/2}
                  T_n^{(k-3)/(k-2)} E_{n,h}^{k/(k-2)} .
\]
All constants so far are independent of \(k\). Raise to \(r\)
and apply Young with conjugate exponents
\((k-2)/(k-3)\) and \(k-2\). For \(0<\delta<1\),
\[
     C_s'\sum_{p\ {\rm in\ block}}w_p Z_{n,p}^r
        \le \delta T_n^r+
          (C/\delta)^{Ck} v^{-t+r}(1+(\log n)/v)^t E_{n,h}^s.   \tag{13}
\]
The exponent of \(v\) here is \(-r(k-2)/2\).
Multiply by \(h^{-r}w(n)\) and sum. Absorb the log factor
in \(n\) by an inflation \(O(n^{1/v'})\) and apply (7).
The block cost is at most
\[
       \delta S(v')+
            (C/\delta)^{Ck}(\log D)^C H^W(v/H)^{M+r}.            \tag{14}
\]
Indeed \(h^{t-r}v^{-t+r}(v/H)^{M+t}
=(h/H)^{t-r}(v/H)^{M+r}\).

Now unroll the multipliers, which by (5) have product
\(O((d/v)^{2^r y})\) between any two log sizes \(v\le d\).
Take a normalizing exponent \(N=M+C_2/k\) with \(C_2\)
fixed so that \(N\ge M+r\) and \(N-2^r y\gg 1/k\)
for all sufficiently large \(k\). If \(M>y\) the latter
gap is bounded below by a positive constant. For any stopping
point \(d\le D\), divide by \(H^W(d/H)^N\), considering
\(d\ge\min(v_0,D)\). By (11) and (14), the normalized
quantity is at most
\[
 C(\log D)^C+
 C\sum_{v<d}(v/d)^{N-2^r y}
       \left(\delta S_*+(C/\delta)^{Ck}(\log D)^C\right),
\]
where \(v=2^j v_0\), the last block is clipped at \(d\),
and \(S_*\) is the maximum of the normalized quantity at all
these stopping points, including arbitrary \(d\) in the
indicated range. Constants are independent of \(k\) since
\(N\) is bounded. The geometric sum is \(O(k)\), or \(O(1)\)
if \(M>y\). In the first case take \(\delta=c_1/k\) and
\(k\asymp\sqrt{\log D/\log\log D}\); in the second take
\(\delta=c_1\) and \(k\asymp\sqrt{\log D}\). With \(c_1>0\)
small absorb the \(S_*\) term. The loss including \(D^{C_2/k}\)
is \(\mathcal E(D)\).

Finally on intervals of length \(h\), the elementary
one-dimensional supremum bound gives
\[
    \|F\|_\infty^s\ll_s h^{-r}
        \left(T_n^r+\left(\int|h F'|^k\right)^r\right).
\]
Indeed bound by the mean plus integral of the derivative,
then use Hölder. Apply the estimate for \(S(D)\) to both
shapes \(\psi,\psi'\). This proves (10).

To return to the sharp supremum, lengths above \(D\) can
be replaced by lengths at most \(2D\): all divisor logs lie
in \([0,D]\) for \(n\le X\). Take \(U'=\min(V,2D)\).
Smooth the prefix at width \(U'\) by a fixed smooth step
constant outside \([-1,1]\). For the difference of two such
prefixes a distance at most \(U'\) apart, use the supremum of
the sum with the derivative shape at that width, by integrating
the derivative in position. Telescope each endpoint separately
down dyadic widths to \(h_*\asymp D^{-B}\), say
\(D^{-B}\le h_*<2D^{-B}\). Each difference of smoothings is a
compact shape at its own scale. The bounded number of widths
between \(D\) and \(2D\), if present, use (10) at \(D\)
with bounded dilations of the shape. Thus (10) and Minkowski
over \(O_B(\log D)\) widths cost at most
\[
                 \ll\mathcal E(D) D^M U^{(W-M)_+}               \tag{15}
\]
in (6), since \(1\le H\ll U\).

The residual at both endpoints costs at most an absolute
constant per \(n\) unless two distinct divisor logs differ
by at most \(2h_*\). The constant contributes \(O(D^y)\).
For the exceptional lists use the trivial \(s\)-power cost
\(O(2^{s\omega(n)})\). Cancel the gcd in a close pair of
divisors to obtain coprime distinct \(a,b\mid n\),
\(|\log(a/b)|\le2h_*\). Their product divides \(n\).
The remaining list has Euler cost \(O(D^{2^s y})\).
With \(J(a)=K^{\omega(a)}\) and a fixed sufficiently large
\(K\), the pair sum costs
\[
       \ll\sum_{\substack{a,b\le X,\ a\ne b\\|\log(a/b)|\le2h_*}}
               \frac{J(a)J(b)}{ab}
           \ll h_*\sum_{a\le X}\frac{J(a)^2}{a}
           \ll h_*D^{K^2}.
\]
Use \(2J(a)J(b)\le J(a)^2+J(b)^2\) and \(O(h_*a)\)
choices of a distinct \(b\) for fixed \(a\). Choose \(B\)
large in terms of the fixed parameters. This proves (15)
for the sharp intervals, finishing the upper bound.

## 5. The lower bounds at two lengths

For \(h=1\) and \(h=\min(U,D/100)\) we prove
\[
    \sum_{\substack{n\in\mathcal N(D)\\n\le X^{1/5}}}
             w(n)\Delta_h(n,f)^s\gg h^W(D/h)^M .                \tag{16}
\]
Taking the larger gives the required lower bound by Section 2.

We use a simple restriction principle. In an Euler product
with odds \(w_p a_p\), \(0\le a_p\le C\), on any set of
prime logs at most \(v\), the expected log product is \(O_C(v)\)
by (5). Therefore on primes with logs at most \(cv\), \(c\)
sufficiently small and fixed, a restriction to log product
at most \(v/10\) retains a positive proportion of the
normalizer by Markov. This applies uniformly also to
coefficients depending on a frequency.

First choose \(a\) on primes of log size at most \(ch\),
with \(\log a\le h/10\), and \(b\) on primes with log sizes
in \((h,cD]\) with \(\log b\le D/10\). An interval of
length \(h\) starting just below zero isolates all divisors
of \(a\) in \(ab\). By (5) and the restriction principle
this gives at least a constant times
\[
                 h^W (D/h)^y
\]
from the primes of \(a\) with coefficients
\(|1+f(p)|^s\) and those of \(b\) with coefficients 1.
For bounded \(h\) the empty list on the first part suffices,
and for bounded \(D/h\) similarly on the second. For the
\(W-s\) term partition all the divisor logs into \(O(D/h)\)
intervals and use the triangle inequality. The same principle
on logs up to \(cD\), now with coefficients \(|1+f(p)|^s\),
gives \(\gg (h/D)^s D^W\).

For the other two terms we may take \(D/h\) sufficiently
large, since otherwise the first estimate suffices.
Choose a fixed nonnegative smooth nonzero shape \(\psi\)
supported in \((0,1/4)\), so that its Fourier transform has
modulus bounded below on \(I=[1,3/2]\). By partial summation
\(\|F_{n,h}\|_\infty\ll\Delta_h(n,f)\); the support length
is \(O(D)\) for these lists. Plancherel on frequencies of
modulus between \(1/h\) and \(3/(2h)\) gives
\[
    \Delta_h(n,f)^s\gg(h/D)^t
          \left(\int_I \prod_{p\mid n}
                  |1+f(p)e^{ix\log p/h}|^2 dx\right)^t .        \tag{17}
\]
Use primes with log sizes up to \(ch\) and in
\((A_0 h,cD]\) only, where \(A_0\) is a sufficiently large
fixed number. On the first list take individual infima on
\(I\) before summing, and restrict to log product at most
\(D/10\). The cost from this list is a factor \(\gg h^W\):
compare the \(s\)-powers of the infima with their values at
frequency zero as in Section 3, using (5) and the restriction
principle.

On the second list put \(R=cD/(A_0 h)\), \(\beta=1/h\).
Take the independent odds \(\rho w_p\) of (8), with
normalizer \(\asymp R^{\rho y}\); require log product
at most \(D/10\), an event denoted by \(E\). For fixed \(x\),
\(\mathbb E[{\bf1}_E Z(x)]\gg1\) by (8) and the restriction
principle applied with the additional local factors
\(L_{f(p)}(x\log p/h)\). Thus
\(\mathbb E[{\bf1}_E(\int_I Z)^t]\gg1\) by Jensen.
This gives the \(\rho y-t\) term of (16).

Partition a fixed positive length of \(I\) into
\(\asymp R\) disjoint subintervals of length \(\asymp1/R\).
For any of them, \(J\), we have
\[
                 \mathbb E[{\bf1}_E(\inf_J Z)^t]\gg R^{d_t}.
\]
Indeed use the product of the individual infima. The loss
in the logarithm of the expectation without the restriction
is \(O(\sum w_p (\log p)/(hR))=O(1)\) by Lipschitz continuity
of \(L_\theta^t\), since \(hR=cD/A_0\) and \(A_0\) is fixed.
Each expected local factor is bounded below by the omission
probability. Apply (8) at \(b=t\) and then the same restriction
principle with the infimum factors. Superadditivity of the
\(t\)-power now gives
\(\mathbb E[{\bf1}_E(\int_I Z)^t]\gg R^{d_t-t+1}\).
Restoring \(R^{\rho y}\), \(h^W\) and \((h/D)^t\) in
(17) gives the term \(C_s y-s+1\) of (16).
Combining the four lower bounds proves Theorem 1.

## 6. The moving Möbius case and a separate check

Lartaux [L, Theorems 1.4, 1.9, 1.11, 1.12] studies the same
moving-length statistic, including complex characters.
In the notation of [L] our \(W\) for characters of order
\(r\) is \(2^{2t-1}\beta_g(r,t)\). The power in (3) is
for a supremum over **both** position and length on
\(0\le v\le V\), not a fixed length and not a fixed prefix.

There is a discrepancy specific to the Möbius lower bound.
The uniform-in-\(V\) reading of [L, v1, Theorem 1.12],
also stated with parameter dependence in [T, Theorem 1.1.14],
uses \(g(n)=\mu^2(n)y^{\omega(n)}\) and includes a lower
term \(X D^{2^t y-t-1} U^t\) in the unnormalized sum,
where \(s=2t\) in both notations. This would give for
\(t=y=1,\ g=\mu^2\) and \(V=D\)
\[
            \sum_{n\le X}\mu^2(n)\Delta_D(n,\mu)^2\gg XD.
\]
Our upper power here is zero. Even away from this endpoint,
at \(t=2,\ y=1,\ V=D\) that term has power 3 while (3)
has power 2. In the passage from characters
to \(\mu\) in [L, Remark 4.2] and [T, Remark 1.4.2] the
reciprocal zeta function replaces a nonvanishing Dirichlet
factor. Its zero at 1 prevents the same uniform lower
comparison on \(|\xi|\le1/V\) as \(V\) grows. This issue
does not arise from the use of a real rather than complex
character. We refer specifically to the cited preprint and
thesis statements, not to any other version.

Here is a separate contradiction to that moving lower bound,
independent of Sections 2–5. Let \(h=D^{1/4}\) and take a fixed
nonnegative smooth probability density supported in \([-1,1]\),
dilated to width \(h\). Convolve the indicator of each interval
of length at most \(D\) with this density. The error in a
Möbius divisor sum is \(O(h\Delta_1(n,\mu))\): it is supported
near the two endpoints with bounded variation, so partition
into unit intervals and use partial summation. By [B,
Theorem 1.3] at \(t=y=1\), its squared sum is at most
\(X D^{1/2+o(1)}\), even with the supremum.

By Fourier inversion the supremum of the smoothed sums is
bounded, for any fixed large \(K\), by a constant times
\[
   \int_{\mathbb R}\min(D,1/|\xi|)(1+h|\xi|)^{-K}
                \prod_{p\mid n}|1-e^{i\xi\log p}|\,d\xi .
\]
For \(|\xi|\le1\), the product has mean square over \(n\le X\)
at most \(O(D^{-1}(1+D|\xi|)^2)\). In fact the elementary
nonnegative multiplicative mean bound gives
\[
    \ll D^{-1}\exp\left(
            2\sum_{p\le X}\frac{1-\cos(\xi\log p)}p\right).
\]
This mean bound follows also by expanding \(\log n\) into
prime powers as in Section 2, with local values bounded by 4.
Partial summation with the prime number theorem replaces the
sum inside, before multiplication by 2, by
\(\int_{\log2}^D (1-\cos(\xi v))\,dv/v\) with error \(O(1)\).
Splitting at \(1/|\xi|\) and integrating by parts gives
\(\log(1+D|\xi|)+O(1)\). For \(|\xi|>1\) the trivial prime
factor bound gives a mean square \(O(D^3)\).
Minkowski therefore bounds the root mean square of the
smoothed supremum by
\[
           \ll D^{-1/2}+D^{1/2}/h+D^{3/2}h^{-K}
           \ll D^{1/4}.
\]
Including the unsmoothing cost yields \(X D^{1/2+o(1)}\)
for the sum of squares, already \(o(XD)\).

## Inputs and distinctions

* [B] R. de la Bretèche and G. Tenenbaum,
  [Oscillations localisées sur les diviseurs](https://tenenb.perso.math.cnrs.fr/PPP/Delta%28n%2Cchi%29.pdf),
  J. London Math. Soc. 85 (2012), 669–693. We refer to the
  corrected author copy, pp. 2–5, including the conjectural
  paragraph before Theorem 1.2. Their weighted moment method,
  the coefficient in (1.13), and the lower terms in (1.10)
  are essential precedents.
* [L] A. Lartaux, [Moments de la fonction Delta de Hooley
  associée à un caractère](https://arxiv.org/pdf/2003.04209v1),
  v1. In addition to the moving-length problem, this source
  already introduces the discrete phase average in (2).
* [T] A. Lartaux, [doctoral thesis](https://www.imj-prg.fr/theses/pdf/alexandre_lartaux.pdf),
  Université de Paris, Chapter 1, pp. 26, 37.
* The [recent weighted estimates for the ordinary
  Erdős–Hooley function](https://arxiv.org/abs/2512.05652v2)
  of de la Bretèche and Tenenbaum concern unsigned divisor
  counts. We make no improvement claim for that case.
* Note 58, *A second transition for moments of the sharp
  Möbius divisor sum*, SHA-256
  6f675cc524325d1fc35f822372d6b292cc0c949e74bb445e67bfacd5c16c5e98.
  Here the supremum argument uses two different powers in
  (12), then Jensen in the prime variable and (13).
  The proof of (3) is self-contained apart from standard
  estimates; Section 6 alone uses the older unit-length
  upper theorem as a separate check.

This is a paper argument on localized divisor sums. It is not
a pointwise two-label B22 estimate or a proof of Goldbach.
No formal verification is claimed.

# A second transition for moments of the sharp Möbius divisor sum

**Research note 58.** 15 December 2026 UTC. AI-assisted paper
draft. We obtain the orders of all fixed real absolute moments
above two, on integers, on reflected primes with fixed radical
of the centre, and on fixed even shifts of primes. There is
a second transition, at order about \(2.78633\). At that point
there is an additional factor \(\log\log Y\). We also estimate
harmonic moments of the integrated absolute sum. The proof uses
a frequency integral of a positive random product, followed by
an induction that adds primes in increasing order.

## 1. Statements and comparison

All logarithms are natural. Put
\[
 M_R(n)=\sum_{\substack{d\mid n\\d\le R}}\mu(d),\qquad
 Y=\min(R,X/R),\quad D=\log Y.
\]
For \(s=2t>2\), write
\[
 \begin{split}
 \rho&=2^t,\qquad C_s=\frac{\Gamma(1+s)}{\Gamma(1+s/2)^2},
 \qquad \eta=C_s-\rho-t+1,\\
 P&=\rho+1-t,\qquad
 \Phi_s(v)=1+\int_1^v r^\eta\frac{dr}{r},\qquad
 B_s(v)=v^{P-2}\Phi_s(v) \quad (v\ge1).
 \end{split}                                                     \tag{1}
\]

**Theorem 1.** As \(Y\to\infty\), uniformly for \(s\) on
compact subintervals of \((2,\infty)\),
\[
                       \mathbb E |M_R(n)|^s\asymp B_s(D) .        \tag{2}
\]
This holds in the following three settings:

* All integers \(1\le n\le X\), including \(Y=\sqrt X\).
* \(n=X-p\), \(p<X\) prime, \(X\) even with its prime
  factors in a fixed finite set, \(Y\le X^{1/2-\epsilon}\).
* \(n=p+d>0\), \(p\le X\) prime, \(d\) a fixed nonzero
  even integer, \(Y\le X^{1/2-\epsilon}\).

Here \(0<\epsilon<1/2\) is fixed. Divide by \(\lfloor X\rfloor\)
or by \(\pi(X)\), respectively. The constants may depend on the
fixed parameters. Strict cutoffs \(d'<R\) in the divisor sum
are also allowed. The lower bounds use only squarefree
\(X/2<n<3X/4\), with the same denominator.

On integers, and on either prime row when \(R=Y\), (2) holds
also for either \((\pm M_R(n))_+^s\), where \(x_+=\max(x,0)\).
On the prime rows when \(R=X/Y\) the analogous assertion for
the two signs is for \((\pm\mu(n)M_R(n))_+^s\).

For fixed \(s\), (2) reads
\[
 B_s(D)\asymp
   D^{\max(2^{s/2}-1-s/2,\ C_s-s)}
 \begin{cases} 1+\log D&s=s_0,\\ 1&s\ne s_0,\end{cases}        \tag{3}
\]
where \(s_0=2.78632565\ldots\) is the unique root of
\(\eta=0\) above two. The first power dominates below \(s_0\).
For instance the third absolute moment has exponent
\(32/(3\pi)-3=0.39530545\ldots\).

Indeed \(C_{2t}\) is the mean of \(A^t\) for
\(A=|1-e^{i\theta}|^2\) on the uniform circle, by the beta
integral. The function \(t\mapsto\eta\) is strictly convex on
\([1,\infty)\): \(a^t\log^2 a\) is strictly convex on
\([1,\infty)\) and its tangent at 2 is negative on \([0,1]\).
Apply this tangent bound and use \(\mathbb E A=2\).
At 1 the value is zero and the derivative is \(1-2\log2<0\)
by the gamma formula; at 2 the value is one. Also \(P>2\)
for \(t>1\). Formula (1) includes the transition window
\(|s-s_0|=O(1/\log D)\).

Here is a harmonic version. For \(g>1\) squarefree let
\[
 b_g(u)=\sum_{a\mid g,\ \log a\le u}\mu(a),\qquad b_1=0.
\]
We use nonnegative prime weights \(w_p\) on \(\log p\le D\)
satisfying, for a fixed \(K\ge1\),
\[
 w_p\le K/p,\qquad \sum_{\log p\le D}|w_p-1/p|\le K.
                                                                    \tag{4}
\]
Write \(w(g)=\prod_{p\mid g}w_p\). In sums of this type all
\(g\) are squarefree with primes in the specified range.

**Theorem 2.** For \(1\le a\le s\) and the same uniformity
in \(s\), with constants also allowed to depend on \(K\),
\[
       \sum_g w(g)\|b_g\|_{L^a(\mathbb R)}^s
           \asymp D^{\rho+s/a-t}\Phi_s(D).                      \tag{5}
\]
The lower bound still holds with \(\log g\le cD\) for any
fixed \(c>0\), and \(\omega(g)\le C\log D\) for a sufficiently
large fixed \(C\). In particular \(a=1\) gives the harmonic
moments of \(J_g=\int |b_g|\) from Notes 56 and 57.

**Prior work.** Aquila [A, Section 11.5, (FS6)] proves the
lower power \(2^{s/2}-1-s/2\) throughout the ranges in (2),
and gives third-moment exponents \(2\sqrt2-5/2\) and
\(2\sqrt3-3\) as lower and upper bounds. The exact branch above
two is left open there. We use the arithmetic sampling and
sieve methods of [A], not its moment upper bound for \(s\le2\).
Granville, Koukoulopoulos and Maynard [G, Theorem 1.3] already
obtain the exponent \(C_{2k}-2k\) for even orders \(2k\ge4\)
in the usual sieve-weight model, with the stronger precision
of a leading constant. We do not obtain that constant.
The number \(C_s\) itself occurs as \(\lambda(t)\) in
de la Bretèche and Tenenbaum [B, (1.13)]. Their Theorems 1.3
and 1.5 concern the supremum over short divisor intervals, a
different statistic. Our proof uses an ordered prime recursion
related to the method for such suprema. Here it is the moment
of an integrated squared Fourier product that selects between
the two powers.

## 2. A random product on one frequency band

Write \(I=[1,3/2]\), \(f(x)=1-\cos x\). On
\(A<\log p\le D\), \(D\ge A\), select primes independently
with odds \(\rho w_p\), meaning probability
\(\rho w_p/(1+\rho w_p)\). Write
\[
 Z(x)=\prod_{p\ {\rm selected}} f(\beta x\log p),\qquad
 d_b=\rho\left(\frac1{2\pi}\int_{-\pi}^{\pi} f(u)^bdu-1\right).
\]
Here \(\beta>0\), \(\beta A\ge1\) and
\(A\ge C_0(1+\log(1+\beta))^3\) with a large absolute
\(C_0\). Use (4) on the range in question. Set \(R_0=D/A\).
We have \(d_1=0\), \(d_t=C_s-\rho\), \(\eta=d_t-(t-1)\).
We claim
\[
        \mathbb E\left(\int_I Z(x)\,dx\right)^t\ll\Phi_s(R_0),
                                                                    \tag{6}
\]
with a matching lower bound for \(\beta=1\) and \(A\) a
sufficiently large fixed constant.

First, uniformly for \(b\ge1\) in bounded sets,
\[
 \begin{split}
 \mathbb E Z(x)^b&\asymp R_0^{d_b},\\
 \mathbb E[Z(x)^bZ(y)]&\ll R_0^{d_b}
           \min(R_0,|x-y|^{-1})^{d_{b+1}-d_b}
                      \qquad(x,y\in I).
 \end{split}                                                     \tag{7}
\]
In the second estimate the minimum can more precisely be
replaced by
\(\max(1,\min(R_0,1/(\beta A|x-y|)))\).
To see this, take the logarithm of the product of expectations.
Apart from \(O(1)\) this gives \(\rho\sum (F(\log p)-1)/p\)
with \(F(v)=f(\beta xv)^b\) or
\(f(\beta xv)^b f(\beta yv)\), by (4). Replace the whole
sum by the integral against \(dv/v\) with error \(O(1)\).
Indeed the prime number theorem with classical remainder
costs \(O((1+v)^2(1+\beta)e^{-c\sqrt v})\) per dyadic
interval \([v,2v]\), by partial summation; the choice of
\(A\) suffices.

Now expand \(f^b\) into its absolutely convergent Fourier
series, with coefficients \(O((1+|j|)^{-2})\) uniformly
by the bounded second derivatives. Nonconstant frequencies
other than \(\pm\beta(x-y)\) contribute \(O(1)\), by parts,
since \(|jx\pm y|\ge1/2\) for \(|j|\ge2\).
The two nearly resonant terms together give the cosine at
\(\beta(x-y)\) with coefficient \(d_{b+1}-d_b\), as seen by
putting \(y=x\) in the constant and resonant terms. The
coefficient is positive, by strict convexity of \(d_b\)
and \(d_0=d_1=0\). The cosine integral is the logarithm of
the more precise factor above, up to \(O(1)\). This proves (7).

For \(1<q\le2\) we give a local bound using this same product
law, keeping \(\rho\) fixed. Anchor one factor at \(x\), then
split the other integral into shells \(r/2<|x-y|\le r\) for
\(r=1,1/2,\ldots\). Use subadditivity of the \(q-1\) power.
On a shell split primes at log size \(1/(\beta r)\), clipped
to \([A,D]\), into low and high products \(Z_l,Z_h\).
For the low part,
\[
   \mathbb E[Z_l(x)\sup_{\rm shell} Z_l(y)^{q-1}]
                        \ll \min(R_0,1/r)^{d_q}.                 \tag{8}
\]
Indeed each selected prime contributes at most
\(f(\beta x\log p)(f(\beta x\log p)+\beta r\log p)^{q-1}\).
This differs from \(f(\beta x\log p)^q\) by at most
\(O(\beta r\log p)\), by concavity, including at a zero.
The expectation errors are summable since
\(\sum_{\log p\le v}(\log p)/p\ll v\). Apply (7) on the
low range. On the high range use Jensen with weight \(Z_h(x)\):
\[
  \mathbb E\left[Z_h(x)
           \left(\int_{\rm shell}Z_h(y)dy\right)^{q-1}\right]
                         \ll r^{q-1},
\]
by (7) at \(b=1\) in its more precise form. Empty prime
ranges cause no problem. Integration over \(x\) gives
\[
 \mathbb E\left(\int_I Z\right)^q
       \ll\sum_{r=2^{-j},\,j\ge0}
                     r^{q-1}\min(R_0,1/r)^{d_q}.                \tag{9}
\]
For \(q=t\le2\) the last sum is comparable to \(\Phi_s(R_0)\),
uniformly even as \(\eta\) passes through zero.

For \(t\ge2\) the deterministic inequality
\[
 \left(\int_I Z\right)^t
      \ll_t\iint_{I^2} Z(x)^{t-1} Z(y)|x-y|^{t-2}\,dx\,dy      \tag{10}
\]
holds for any nonnegative continuous density. Enclose its
middle two quartiles in an interval of length \(r\).
For each \(x\) there, one outer quartile is at distance
at least \(r/2\). Jensen on the middle half proves (10),
the zero-mass case being immediate. Apply (7) with \(b=t-1\).
Since
\[
 d_t-d_{t-1}=C_s-2C_{s-2}=(2-2/t) C_{s-2}>t-1
\]
by \(C_{s-2}\ge2^{t-1}\), the integral in the distance is
dominated by the scale \(1/R_0\), giving \(O(R_0^\eta)\).
This proves the upper half of (6).

## 3. Mass on every scale at the crossing

Take \(\beta=1\), \(A\) fixed. For a subinterval \(J\subset I\)
of length \(1/D\le r\le 1/A\), split the primes at log size
\(1/r\). Then
\[
 \mathbb E(\inf_J Z_l)^t\gg r^{-d_t},\qquad
                     \mathbb E\int_J Z_h\asymp r.               \tag{11}
\]
For the first assertion take the product of the individual
infima as a lower bound. Relative to the expectation of the
product at any fixed point, the local losses in the logarithms
are \(O(w_p r\log p)\), since \(f^t\) is Lipschitz and each
expected factor is bounded below by the probability of
omitting that prime. Sum these errors and apply (7).
Thus \(\mathbb E(\int_J Z)^t\gg r^{t-d_t}\). For \(\eta\)
bounded away from zero above, disjoint intervals of length
\(1/D\) give the required lower bound. For \(\eta\) bounded
away from zero below, use Jensen on \(I\).

Near the crossing choose \(1<q<t\), \(q<2\), so
\(d_q<q-1\) with a fixed gap. This is possible at the
crossing by strict convexity between 1 and \(t\), hence
uniformly on a neighbourhood, keeping \(q\) fixed. For the
high product in (11), any \(J'\subset J\) of length \(r'\)
satisfies
\[
              \mathbb E\left(\int_{J'}Z_h\right)^q
                          \ll (r')^q (r/r')^{d_q}.              \tag{12}
\]
Indeed repeat (8)–(9) starting at radius \(r'\), with
the low factor bounded by \(O((r/u)^{d_q})\) on the
shell of radius \(u\le r'\), since the starting log size
is \(1/r\). The gap makes the geometric sum bounded.

Partition \(J\) into \(b\) equal children \(J_i\), with a
sufficiently large fixed integer \(b\). With probability
bounded below independently of \(J,D\), the high mass of
\(J\) exceeds \(cr\) for a small fixed \(c>0\), while no
child high mass exceeds \(cr/2\). Indeed the first event
has probability bounded below by (11), (12) and Hölder.
The union of the bad child events has probability
\(O_c(b^{1-q+d_q})\) by (12).

For nonnegative \(x_i\) the increment
\((\sum x_i)^t-\sum x_i^t\) is increasing in every coordinate.
On the event just obtained this increment for the high masses
is at least \((1-2^{1-t})(cr)^t\). For the full masses
we can multiply this lower bound by \((\inf_J Z_l)^t\).
Independence and (11) give expected increment
\(\gg r^{t-d_t}\). Start with an interval of length \(1/A\)
and telescope these increments down its \(b\)-adic tree,
using all parents of length at least \(1/D\). Along with
Jensen at the top, this gives a lower bound comparable to
\(1+\sum_{b^j\le D/A} b^{j\eta}\), as required. This
establishes (6) with the lower estimate, including the
full factor \(1+\log D\) at equality.

## 4. From Fourier energy to a smooth moment

Take \(\psi\) from a bounded set of smooth compactly supported
functions with common compact support. Put, for \(h>0,\ D\ge1\),
\[
 F_g(u)=\sum_{a\mid g}\mu(a)\psi((u-\log a)/h),\quad
 Q=\max(1,D/\max(h,1)),\quad
 H=1+\log^+(1/h).
\]
Here \(F_1(u)=\psi(u/h)\). With (4), we prove
\[
 \begin{split}
  \sum_g w(g)(\|F_g\|_2+h\|F'_g\|_2)^s
       &\ll h^t Q^\rho\Phi_s(Q) H^C,                             \tag{13}\\
  \sum_g w(g)\|F_g\|_s^s
       &\ll h Q^P\Phi_s(Q) H^C.                                  \tag{14}
 \end{split}
\]
The constants \(C\) can increase between estimates. Both hold
also with the extra factor \(g^{1/D}\), since the inflation
\(w_p\mapsto w_p p^{1/D}\) preserves (4) up to constants by
\(\sum_{\log p\le D}(\log p)/p\ll D\).

Use the Fourier transform with kernel \(e^{-iu\xi}\).
Plancherel bounds the squared norm on the left of (13) by a
constant times
\[
 h^2\int_{\mathbb R} (1+h^2\xi^2)|\widehat\psi(h\xi)|^2
                   \prod_{p\mid g}|1-e^{i\xi\log p}|^2 d\xi .
\]
Partition positive frequencies into \(\xi=(B/h)x\) with
\(x\in I\) and \(B=(3/2)^j,\ j\in\mathbb Z\); the negative
blocks are similar. Use Minkowski with exponent \(t\) over
the lists \(g\). A block is bounded pointwise by
\[
 C_N hB(1+B)^{-N}
               \int_I\prod_{p\mid g}|1-e^{i\beta x\log p}|^2dx,
          \qquad \beta=B/h .
\]
For \(\log p\le1/\beta\) the product factors can be replaced
by their suprema: the \(t\)-power Euler cost is bounded since
\(\sum_{\log p\le1/\beta}w_p(\beta\log p)^s\ll1\).
Take \(A=\max(1/\beta,C_0(1+\log(1+\beta))^3)\).
The remaining primes up to log size \(A\) cost at most
\((1+\log(1+\beta))^C\) times a constant by the trivial
factor 4 and Mertens, since this remaining range is empty
if \(A=1/\beta\).

For log sizes above \(A\), writing \(|1-e^{ix}|^2=2f(x)\)
gives exactly the random law in (6) for the \(t\)-power
of the integral, with normalizer
\(\prod(1+\rho w_p)\asymp(D/A)^\rho\) if \(A<D\).
Thus its harmonic sum is
\(O(R_0^\rho\Phi_s(R_0))\), taking \(R_0=\max(1,D/A)\).
Now \(R_0\ll Q\max(1,B)\) and
\(\Phi_s(vw)\ll\Phi_s(v)w^C\) for \(v,w\ge1\), uniformly
on the stated compact sets, by (1). This costs only a fixed
power of \(1+B\), and \(1+\log(1+\beta)\ll H(1+B)\).
Take \(N\) large and sum the block norms; \(B\) itself
ensures convergence at zero. This proves (13).

We turn to (14). For fixed \(h\) let
\(\mathcal Z(v)=\sum_{g:\ p\mid g\Rightarrow\log p\le v}w(g)\|F_g\|_s^s\), the
sum here being over lists with **all** prime logs at most \(v\).
Start at \(v_0=C_1\max(h,H)\) with \(C_1\) large. Then
\[
             \mathcal Z(\min(D,v_0))\ll h H^C .                 \tag{15}
\]
When \(h<1\), the triangle inequality gives
\(\|F_g\|_s^s\ll h 2^{s\omega(g)}\), so Mertens suffices.
For \(h\ge1\) we have \(\|F_g\|_s^s\ll(h+\log g)\|F_g\|_\infty^s\).
Absorb \(1+(\log g)/h\) into the weights by \(g^{1/h}\),
which has bounded inflation cost up to \(v_0=C_1 h\).
Fourier inversion and Minkowski now give a bounded \(s\)-power
sum of the suprema. Indeed for each frequency \(\xi/h\) the
Euler product with prime weights multiplied by
\(|1-e^{i\xi(\log p)/h}|^s\) is \(O((2+|\xi|)^C)\):
use the difference bound up to log size \(h/(1+|\xi|)\),
then Mertens and the constant bound. Rapid Fourier decay gives
(15).

Insert primes in increasing order. At a new prime \(p\),
\(F_{gp}(x)=F_g(x)-F_g(x-\log p)\). In
\[
 |a-b|^s\le |a|^s+|b|^s+
    C_s'(|a|^{s-1}|b|+|b|^{s-1}|a|)
\]
the first two terms yield multiplier \(1+2w_p\) on the
previous sum, with no extra constant. Group the nonnegative
cross terms into blocks \(v<\log p\le2v\), \(v\ge v_0\),
possibly clipped at the upper end. Extend the earlier lists to
all \(g\) with prime logs at most \(v'=\min(2v,D)\); after
taking the cross bound there is no need to exclude \(p\mid g\).

In a block, for either translation sign,
\[
 \sum_{v<\log p\le v'} w_p|F_g(x\pm\log p)|
          \ll \frac1v(\|F_g\|_1+h\|F'_g\|_1).
\]
Indeed each full cell of log length \(\min(h,1)\) has weight
\(O(\min(h,1)/v)\) by Brun–Titchmarsh; the log of the physical
interval length is \(\gg v\) by the choice of \(v_0\).
Use the full cell even at a clipped end, and bound the supremum
by the mean plus the integral of the absolute derivative.
Thus for each \(g\), with \(U_g=\|F_g\|_2+h\|F'_g\|_2\),
the cross cost before its weight is
\[
    \ll v^{-1}(h+\log g)^{1/2} U_g\int |F_g|^{s-1}.             \tag{16}
\]
For \(2<s\le3\) use Hölder on the support of length
\(O(h+\log g)\). For \(s>3\) use
\[
 \int |F_g|^{s-1}\le
   (\|F_g\|_s^s)^{(s-3)/(s-2)} U_g^{2/(s-2)}
\]
and Young's inequality. In both cases (16) is bounded by
\[
    \delta\|F_g\|_s^s+
      C_\delta v^{1-t}(1+(\log g)/v)^C U_g^s
\]
for any fixed \(\delta>0\), uniformly on compact sets of \(s\).
Use (13) with upper log size \(v'\), absorbing the polynomial
by \(O(g^{1/v'})\). With
\(Q_v=\max(1,v/\max(h,1))\), the whole block costs
\[
       \le\delta\mathcal Z(v')+
          C_\delta h Q_v^P\Phi_s(Q_v) H^C ,
\]
since \(v^{1-t} h^t Q_v^\rho\le h Q_v^P\).

Unroll the prime multipliers, noting that from log size \(v\)
to \(D\) their product is \(O((D/v)^2)\) by (4) and Mertens.
Sum the block costs for \(v=2^j v_0<D\) and add (15) times
the corresponding initial multiplier. The dyadic series after
normalizing by \(h Q^P\Phi_s(Q)H^C\) is bounded since \(P>2\)
with a fixed gap and \(\Phi_s\) is increasing. More explicitly
the terms with \(\delta\) cost at most a constant times
\(\delta\sum_{v<D}(v/D)^{P-2}\) times the maximum of the
normalized \(\mathcal Z\) up to \(D\), where this sum is over
the indicated dyadic starts. The same estimate holds at every
earlier stopping point. Choose \(\delta\) small and absorb.
This proves (14).

## 5. The sharp harmonic profile and its signs

We first obtain the upper half of (5). For any fixed \(C>0\),
\[
     \sum_g w(g)(1+(\log g)/D)^C\|b_g\|_s^s
                                \ll D^P\Phi_s(D).                \tag{17}
\]
To see this, use \(\log g\le D\) and then successive ranges
\(2^{j-1}D<\log g\le 2^jD\), \(j\ge1\). In each put
\(V=2^j D\), taking \(j=0\) in the first range.
On \(0\le u\le\log g\), replace the step \(1_{x\ge0}\)
at \(x=u-\log a\) by the indicator of \([0,2V]\).
Resolve that interval, up to null sets, into one smooth
profile of width \(V\) and two sequences of smooth endpoint
bumps of widths \(h=2^{-k}V\), \(k\ge0\), with uniformly
bounded smooth shapes. For example, telescope smooth cutoffs
transitioning across the endpoints on these scales. Only
full-line upper bounds are needed. Apply (14) with inflated
weights \(w(g)g^{1/D}\) and sum the \(s\)-th roots by Minkowski.
For \(h\ge D\) the resulting moment cost is \(O(V)\);
for \(1\le h<D\) the bound per bump is
\(O(D^P\Phi_s(D)h^{1-P})\), and below one it is
\(O(D^P\Phi_s(D)h(1+\log(1/h))^C)\). Both sums of roots
are geometric up to fixed powers of the scale index.
Remove the inflation, gaining \(e^{-2^{j-1}}\) for \(j\ge1\).
This proves (17). Hölder on the support then gives (5) above,
including for \(a=1\).

We need a lower estimate also for the following two functions:
\[
 \begin{split}
 U_g(u)&=b_g(u),\\
 U_{g,z}(u)&=b_g(u)+\sigma_g b_g(u-v(z)),\qquad
     v(z)=v_*-\log z,\quad z\in I_0=[0.56,0.69],
 \end{split}
\]
with arbitrary \(v_*\in\mathbb R\), \(\sigma_g\in\{-1,1\}\).
In the first case read \(U_{g,z}=U_g\). We claim
\[
 \sum_{g\in\mathcal G}w(g)\int_{I_0}\|U_{g,z}\|_s^s dz
                             \gg D^P\Phi_s(D),                  \tag{18}
\]
where \(\mathcal G\) comprises \(1<g\le e^{cD}\) with
\(\omega(g)\le C\log D\) and primes above any fixed threshold.
For a band \(I\) as in Section 2 let
\(E_g=\int_I\prod_{p\mid g}|1-e^{ix\log p}|^2dx\).
Plancherel for \(b_g\), whose Fourier transform off zero
is \(\prod_{p\mid g}(1-e^{-ix\log p})/(ix)\), gives
\[
             \int_{I_0}\|U_{g,z}\|_2^2dz\gg E_g\quad(g>1).
\]
Indeed the average of \(z^{ix}\) has modulus strictly below
one uniformly on \(I\), so the extra squared multiplier in
the second case has mean bounded below. Jensen and Hölder on
a support of length at most \(2\log g\) give the lower bound
\(\gg_c D^{1-t} E_g^t\) for the \(z\)-integral in (18).

Restrict prime logs to \((A,c_1D]\) with \(A\) fixed large
and \(0<c_1<\min(c,1)\). By (6) and its lower half, the sum
of \(w(g)E_g^t\) without the size and count restrictions is
\(\asymp (c_1D)^\rho\Phi_s(c_1D)\), since
\(|1-e^{ix}|^2=2f(x)\). The upper bound holds also with
inflation \(g^{1/(c_1D)}\), with constants independent of
\(c_1\). Thus the part with \(\log g>cD\) is negligible
relative to the lower bound on choosing \(c_1\) small.
The part with \(\omega(g)>C\log D\) is negligible for \(C\)
large by inserting \(2^{\omega(g)-C\log D}\), using
\(E_g^t\ll2^{s\omega(g)}\) and Mertens. Remove \(g=1\).
Since \(c_1\) is now fixed this proves (18). It also gives
\(\sum_{\mathcal G}w(g)\|b_g\|_2^s\gg D^\rho\Phi_s(D)\).

For \(2\le a\le s\), the latter bound and the size restriction
give the lower half of (5). For \(1\le a<2\), interpolate
\(\|b_g\|_2\le\|b_g\|_a^\theta\|b_g\|_s^{1-\theta}\),
\(1/2=\theta/a+(1-\theta)/s\), then apply Hölder over \(g\)
and (17). This gives exactly (5), since \(\theta\) stays
bounded away from zero.

For \(w_p=1/p\) we may replace \(|U_{g,z}|^s\) in (18) by
either signed part \((\pm U_{g,z})_+^s\) when
\(\sigma_g=-\mu(g)\), as well as for the single function.
Here is the sign argument. First use (18) with \(c/100\)
instead of \(c\) and sign \(+\mu(g)\) in the two-term case.
Adjoin one prime \(p\) with \(cD/3\le\log p\le 2cD/3\),
excluding \(|\log p-|v(z)||\le 2cD/100\) for **any**
\(z\in I_0\). Since \(v(z)\) varies over bounded length,
the reciprocal prime sum still has a fixed positive lower
bound by Mertens. Each \(gp\) is recovered uniquely by
its largest prime. With sign \(-\mu(gp)=+\mu(g)\) its
function is the old one minus its translate by \(\log p\),
by the prime difference identity. The two supports are
disjoint by the exclusion and the size of \(g\). The
integrated power of either sign of this difference is exactly
the integrated absolute power of the old function. This proves
the signed version, even with the desired sign chosen separately
for each final list and each \(z\).

## 6. Upper bounds at a fixed arithmetic cutoff

We give details of the transfer, since the moment upper theorem
in [A] stops at order two. The selection of two prime scales,
the repeated-prime dilation and the endpoint discards below
are from [A, Sections 2–4 and 7]. We replace its smooth moment
estimate by (14).

Write \(L=\log X\), \(W=X\) for the integers and \(W=X/L\)
for either prime row. We may discard \(n=1\), and \(n>X\)
on a shifted row, at cost \(O(X^{o(1)})\). For nonnegative
multiplicative \(F\) with \(F(1)=1\) and \(F(p^k)\le B\)
for every prime power, we use
\[
       \sum_{\rm row}F(n)
             \ll_B \frac W L \exp\left(\sum_{p\le X}\frac{F(p)}p\right)
                                                                    \tag{19}
\]
on \(n\le X\), with dependence on the fixed row parameters
understood. This is the usual multiplicative mean bound for
integers, and [A, (7) and Section 7] for prime rows. The latter
follows from Henriot's corrected Theorem 5 [H] applied to
\(n,X-n\) or \(n,n-d\), majorizing the prime slot by the
indicator of no factors through \(X^{1/10}\) outside the few
smaller primes. In particular the two-root sieve product is
\(O(L^{-2})\) as there are only fixed exceptional prime
divisors of \(X\) or \(d\), and the second slot contributes
\(O(1)\) to the logarithm of the positive Euler upper bound.
For the uniform growth hypothesis with \(B\ge1\) use \(B^{\omega(n)}\ll_e n^e\)
for each \(e>0\). In particular, for \(J=Y^{5/4}\), the
row sum of \(B^{\omega(n;\le J)}\) is \(O_B(WD^{B-1})\)
for \(B\ge1\), with the count restricted to primes at most \(J\).

For \(n>1\), set \(\Delta=\log(X/\operatorname{rad} n)\).
Squarefree complementation changes the large cutoff into
the opposite endpoint convention at \(\operatorname{rad} n/R\),
up to the unit sign \(-\mu(\operatorname{rad} n)\).
Thus the step tests \(x=\log a+j\Delta\) against \(D\)
for squarefree \(a\mid n\), where \(j=0\) or 1.
Use one smooth profile at scale \(D\) and dyadic bumps of
width \(h=D/2^k\) around \(D\), with bounded smooth shapes
as in Section 5. Extend the step smoothly on the negative
axis for the initial profile, and keep the bumps in
\([3D/4,5D/4]\), stopping at \(h\asymp D^{-B_0}\) for
a large fixed \(B_0\) chosen below. All effective divisors
use primes at most \(J\). For the initial smooth term,
Fourier inversion, Minkowski and (19) give a total \(s\)-th
moment \(O(W/D)\): as in (15) the weights
\(|1-e^{i\xi\log p/D}|^s\) up to \(J\) cost a fixed power
of \(2+|\xi|\) in the exponential, and the unit weights
above \(J\) cost \(O(L/D)\). The moving shift contributes
only a phase.

For a bump try \(u=1/64,1/128,\ldots\) down to
\(u_{\min}\asymp 1/(K_1\log D)\) with \(K_1\) sufficiently
large. Use the first scale for which the products of the
distinct prime factors of \(n\) up to \(z=Y^u\) and \(Z=X^u\)
are at most \(Y^{1/8}\) and \(X^{1/8}\), respectively.
If the previous scale failed, insert
\(e^{-1/(16u)}\) times one of the inflations
\(p^{1/\log H_0}\) on selected primes up to
\(H_0=Y^{2u}\) or \(X^{2u}\), summing both possibilities.
This majorizes the failure indicator and the inflation
has bounded local size and bounded total harmonic excess.
Failure even at the last scale costs \(O(WD^{-20})\)
by the analogous factor \(e^{-1/(8u_{\min})}\), the crude
\(s\)-power bound \(O(2^{s\omega(n;\le J)})\), and (19).

We may discard \(n<X/Y^{1/16}\), \(n/\operatorname{rad} n>
Y^{1/16}\), and repeated primes above \(X^{u_{\min}}\), at
cost \(O(WD^{-20})\) per bump. On prime rows discard also
the prime slot up to \(\sqrt X\) and the fixed exceptional
primes. Indeed the short initial range has mass
\(O(W/Y^{1/16})\) by interval sieving or counting.
The square-part condition forces a square divisor \(a^2\)
with \(a>Y^{1/32}\). On the prime rows up to \(a=X^{1/4}\)
use Brun–Titchmarsh in the resulting reduced class at cost
\(O(W/(a\varphi(a)))\); nonunits have already been discarded.
Above this use \(O(X/a^2)\), also valid throughout on integers.
Apply the same estimates for a repeated large prime, using
\(X^{u_{\min}}\) as threshold. These savings dominate
arbitrary powers of \(D\), by partial summation and
\(X^{u_{\min}}\ge\exp(cD/\log D)\). Use Cauchy with (19)
at \(B=2^{2s}\) for the weights.

Now \(\Delta\le D/8\). Split the list at \(z\), retaining
the small-prime difference \(F_g\) from Section 4 with
\(g=\prod_{p\mid n,\ p\le z}p\), reflecting the bump shape
if needed. Each translate for a large-prime sublist \(e\)
from \((z,J]\) which is nonzero has some contributing divisor
\(a\) with \(Y^{5/8}\le a\le Y^{5/4}\). Thus \(e\) has a
prime \(q>z\). Also
\(\operatorname{rad} n/a\ge X/Y^{11/8}\ge X^{5/16}\), so
the complement has a prime \(r>Z\), different from \(q\).
Bound the \(s\)-power of the translate sum by the sum of
its \(s\)-powers times \(2^{(s-1)\omega(n;(z,J])}\).
In each surviving term overcount by all these choices, and put
\(n=mqr,\ e=qe'\). Then \(r\nmid mq\) and \(e'\) uses
primes of \(m\) in \((z,J]\). Removing \(q,r\) changes the
count factor and inflations by bounded factors only.

Fix \(m,q\). Put \(V=X/(mq)\), \(h_1=\min(1,h)\) and bin by
\(bh_1\le\log(V/r)<(b+1)h_1\), \(b\ge0\) an integer.
Every relevant full interval has length comparable to
\(h_1 V e^{-bh_1}\) and exceeds \(Z^{1/2}\) for large \(D\).
Sieve for \(r\), and on prime rows for \(X-mqr\) or \(mqr-d\)
as well. Writing
\[
    C(m)=\prod_{\substack{p\mid m\\p>2}}\frac{p-1}{p-2},
\]
the count is at most
\[
      \ll C(m) h_1 V e^{-bh_1}
       \begin{cases}
        (uL)^{-1}&\text{integers},\\
        (uL)^{-2}&\text{prime rows}.
       \end{cases}
\]
This is [A, (8)]: there is one root in the first case,
two in the second except at primes dividing \(mq\) or
the fixed exceptional product. The possible loss from
\(q\) is bounded. The dimension-at-most-two upper sieve
can sift through a small fixed power of \(Z\) on each
full interval, with integer errors bounded by the number
of roots per squarefree modulus. The local condition
\((mq,X)=1\) or \((mq,d)=1\) holds for retained prime rows.

Indeed the translated argument of the small-prime bump,
up to reflection and a fixed location, is
\[
       (1+j{\bf1}_{q\mid m})\log q+\log e'
               + j(\log(m/\operatorname{rad}m)+\log(V/r)).
\]
Replace the last logarithm by \(bh_1\) at cost of a
supremum over shifts of length at most \(h\). Treat both
dilations of \(\log q\) separately, enlarging each to all
\(z<q\le J\). The remaining sampling weight \(1/q\) has
mass \(O(h/(uD))\) per cell of log length \(h\), also
after dilation. For \(h\le1\) apply Brun–Titchmarsh as
above, since \(\log z\gg D/\log D\) and \(h\gg D^{-B_0}\);
for longer cells subdivide. Thus the sum of the sampled
\(s\)-powers, including the shifts, is at most
\[
       \ll \frac1{uD}
            \big(\|F_g\|_s^s+h^s\|F'_g\|_s^s\big),              \tag{20}
\]
by the local Sobolev bound on cells enlarged by a fixed
factor. This bound is independent of all other translations.

Sum \(h_1 e^{-bh_1}\) at bounded cost. In the remaining
harmonic sum over \(m\) with factor \(C(m)\), the large
primes in \((z,J]\) cost at most \(2^s\) per prime including
the choices of \(e'\); larger ones carry unit weight apart
from \(C(m)\) and the bounded-mass inflation. The Euler cost
above \(z\) is \(O(u^{-C}L/D)\) by Mertens. On primes at
most \(z\), summing all positive powers gives local masses
\(C(p)/(p-1)\) times the retained inflation. For (20)
extend the list sum to primes at most \(Y\) with the same
masses, by positivity. They satisfy (4). Apply (14) to the
shape and its derivative, since the factor \(h\) compensates
for differentiation. Combining all factors, the bump costs
\[
           \ll W D^{-2} h Q^P\Phi_s(Q)H^C                       \tag{21}
\]
in \(s\)-th moment, plus the discarded costs. Indeed all
powers of \(1/u\) are summable with \(e^{-1/(16u)}\) after
the first scale. Summing the roots of (21) as in (17) gives
\(O(WB_s(D))\) for the moment.

Finally the residual window has physical log width
\(\delta\ll D^{-B_0}\) around the step; use a full window of
that order. A nonzero residual requires \(a\) near \(Y\)
for \(j=0\), or a divisor \(a'=\operatorname{rad} n/a\)
near \(X/Y\) for \(j=1\), within this log width. In the
first case count multiples or use Brun–Titchmarsh modulo
\(a\) on prime rows, at total cost
\(O(W(\delta+1/Y)(1+\log D))\), since
\(a/\varphi(a)\ll 1+\log D\) there. In the second case
write \(n=ka'\), \(k\le2Y\), and count integers or sieve
the prime slot over the full interval of length
\(\asymp\delta X/Y\) in \(a'\). On prime rows this costs
\(O(\delta W k/(Y\varphi(k)))\) per \(k\), using reduced
classes after the same small-prime discards. On integers the
total is \(O(\delta X+Y)\). With \(\sum_{k\le2Y} k/\varphi(k)
\ll Y\), Cauchy and (19) again give \(O(WD^{-20})\) for
the residual moment by fixing \(B_0>50+2^{2s}\) uniformly
on the given compact set. This handles atoms as well.
The upper bounds of Theorem 1 follow.

## 7. Lower bounds on the three rows

For clarity we detail how (18) supplies the needed arithmetic
lower bound. This transfers the construction of Note 56,
Sections 6–7, and [A, Sections 5, 10 and 11.4]. Use \(w_p=1/p\),
\(g\le Y^c\), where \(c<1/100\) is fixed sufficiently small.
Use the signed version of (18). All lists have
\(\tau(g)\ll D^C\); thus the weights below, their numbers of
knots and their total variations on the relevant log lines
are bounded by fixed powers of \(D\). We write \(z=n/X\)
and use \(I_0\) from Section 5.

**Integers, \(Y\ge X^{1/3}\).** Take \(n=gqr,\ z\in I_0\)
with distinct primes \(q,r>Y^{1-2c}\). Multiplicity is at
most two since the smaller part identifies \(g\). As \(g<R\)
and \(qr>R\), we have
\[
 M_R(n)=-b_g(\log(R/q))-b_g(\log(R/r)).
\]
For strict cutoffs use the corresponding open steps.
In continuous coordinates \(u=\log(R/q)\),
\(\log(R/r)=\log g-u+v(z)\), \(v_*=\log(R^2/X)\).
Off the knots \(b_g(\log g-x)=-\mu(g)b_g(x)\), by
complementing divisors. The expression is thus
\(-U_{g,z}(u)\) with the sign \(-\mu(g)\) of Section 5.
Where either term contributes one prime variable lies in
\([R/g,R]\) and the other is at least \(X/(2gR)\), hence
both satisfy the lower cutoff. The Jacobian is
\(dq\,dr=(X/g)\,du\,dz\) in absolute value and each prime
density is \(\gg 1/D\).

To justify the replacements, for fixed \(q\) partial
summation with the prime number theorem costs
\(O(D^C e^{-c_0\sqrt D}X/(gq))\) in replacing the prime
sum over \(r\) by \(dr/\log r\), since the weight including
the range conditions has polynomial variation. Sum the
reciprocals of \(q\), then do the other replacement at
fixed continuous \(r\). The diagonal costs at most
\(O(D^C\sqrt{X/g})\) per \(g\). As \(\sum_g 1/g\ll D\)
on these lists, the total errors are \(O_A(XD^{-A})\)
for each fixed \(A\). Equation (18) gives
\(\gg XD^{-2}D^P\Phi_s(D)\) for either sign.

**Integers, \(Y<X^{1/3}\).** Now take \(n=gmqr\), where
\(m\le X^{1/12}\) is squarefree with all primes greater than
\(Y\), including \(m=1\); also \(Y/(2g)\le q\le Y\),
\(z\in I_0\), and \(q,r\) are prime. Then \(r>\sqrt X\),
\(q\) is the largest prime at most \(Y\) in \(n\), and the
representation is unique. By Mertens,
\(\sum_m 1/m\asymp L/D\): for the lower bound the term 1
suffices if \(L/D\) is bounded; otherwise take independent
odds \(1/p\) on \(Y<p\le X^{c_1}\) with \(c_1\) small, and
use Markov since the expected log product is \(\le 2c_1 L\).

At \(R=Y\) the value is \(-b_g(\log(Y/q))\); at \(R=X/Y\)
complementation gives \(\mu(g)\mu(m)b_g(\log(zY/q))\)
with the opposite endpoint convention. Replace \(r\) first
by its continuous prime density, substitute \(z\), and then
replace the reciprocal \(q\)-sum at fixed \(z\) by
\(dq/(q\log q)\). As above, the errors are respectively
\(O(D^C e^{-c_0\sqrt L}X/(gmq))\) per \(g,m,q\) and
\(O(D^C e^{-c_0\sqrt D})\) in the reciprocal sum after
normalizing the \(r\)-density by \(1/L\). In the latter
replacement \(L/\log(Xz/(gmq))\) and its variation are
bounded. The harmonic bounds on \(g,m\) make both errors
\(O_A(XD^{-A})\) in total. The log coordinate of \(b_g\)
covers its support, and the resulting lower bound has
factor \(X/(gmLD)\) times its signed integral. Sum over
\(m\) and use (18) for each \(m\) to obtain the same
lower bound as before.

**Prime rows.** Exclude from \(g\) all prime divisors of
\(X\) on the reflected row or of \(d\) on the shifted row.
Fix a sufficiently small \(\kappa>0\) in terms of
\(\epsilon\), then \(c>0\) sufficiently small compared
to \(\kappa\). Put \(Z=Y^\kappa\). Use
\[
       n=em,\quad e=gq,\quad Y/(2g)\le q\le Y,\quad
       q\text{ prime},\quad P^-(m)>Z,\quad z=n/X\in I_0
\]
with prime slot \(X-n\) or \(n-d\) as appropriate.
Discard \(m\) with a divisor in \([Y^{1-c}/2,Y]\).
After this discard \(g\) is the small-prime part and
\(q\) is unique. For cutoff \(T=Y\) or \(T=zY\), terms
avoiding \(q\) cancel: each divisor of \(m\) enters with
all divisors of \(g\) or none. Since \(qZ>Y\), the result
is \(-b_g(\log(T/q))\) with the required strictness.
On squarefree partners complementation therefore handles
the large cutoff with the factor \(\mu(n)\) in the
one-sided assertion.

For each \(g,q\) split \(I_0\) into intervals of constant
short value, deleting the knots and intervals of length
below \(Y^{-3c}\). With \(1/e\) weights the discarded
continuous contribution is \(O(D^C Y^{-3c})\), since
there are at most \(D^C\) intervals per list and prime,
and the sign-part powers are polynomially bounded.
No individual discrete approximation on these tiny
intervals is needed. On each retained interval \(I'\)
the number of partners after the divisor discard is at least
\[
         c_2\frac{X |I'|}{L\varphi(e)\log Z}
               \quad\text{less sieve remainders}.               \tag{22}
\]
We recall its verification to make the uniformity in the
weight clear.

Sieve in the prime slot, with log weight in the required
reduced class modulo \(e\). A prime \(p\le Z\) outside
the fixed exclusions has density \(1/p\) in \(m\) if
\(p\mid e\), and \(1/(p-1)\) otherwise, by passing to \(ep\).
The fixed excluded primes cannot divide \(n\) in the central
range. The dimension-one linear sieve at level \(Z^4\)
gives a positive constant times the main scale in (22),
after removing the log weight. Here the product lower bound
and the sieve dimension condition follow from Mertens.
Take \(\kappa\) small enough that
\(eZ^4\le Y^{1+c+4\kappa}< X^{1/2-c_\epsilon}\).
The total remainders, even with the sign-part weights,
are \(O_A(XL^{-A})\) by Bombieri–Vinogradov with maximal
endpoints. Indeed a modulus \(b=ef\) occurs with weighted
multiplicity \(O(D^C\tau(b)^2)\). For maximum discrepancies
\(\Delta_b\) in prime-log sums through \(2X\) over endpoints
and reduced residues, use Cauchy with the bound
\(\sum_b\tau(b)^4\Delta_b\ll XL^C\) by Brun–Titchmarsh
and the elementary divisor moment bound. Prime powers in
the Mangoldt version cost \(O(X^{1/2}L^2)\) per modulus,
admissible at this level.

For a forbidden \(v\mid m\) put \(m=vu\).
The interval in \(u\) has length \(X|I'|/(ev)\)
at least \(XY^{-2-4c}\gg X^{c_\epsilon}\).
Upper sieve \(u\) and the prime form \(X-evu\) or \(evu-d\)
through \(Z\), and the prime form through \(X^{c'_\epsilon}\)
for small fixed \(c'_\epsilon\), with \(\kappa\) sufficiently
small. The bound is
\[
                     \ll\frac{X|I'|}{L\varphi(e)v\log Z}.
\]
Indeed the local root counts are two then one away from
primes of \(ev\) and the fixed exclusions. The loss is
\(O((e/\varphi(e))(v/\varphi(v)))\) with \(v/\varphi(v)\ll1\)
since \(v\) is \(Z\)-rough and \(v\le Y\). The upper sieve
of dimension at most two may use a fixed sufficiently high
power of \(X^{c'_\epsilon}\) for its level, with integer errors
\(O(2^{\omega(b)})\) per squarefree modulus, negligible by
the length bound. The sum of \(1/v\) over the possible rough
integers is \(O((1+cD)/\log Z)\) by an upper sieve on dyadic
intervals. Taking \(c\) sufficiently small after \(\kappa\)
absorbs less than half the original lower term, proving (22).

After this discard all repeated primes must exceed \(Z\);
the square-divisor argument of Section 6 costs
\(O(X/(ZL)+X^{3/4})\) partners, negligible even with
the weights by uniqueness. Sum (22), using
\(1/\varphi(e)\ge1/(gq)\). The reciprocal \(q\)-sum before
deleting the short cells is bounded below, for each \(z\),
by \(1/D\) times the corresponding signed integral on the
log axis up to \(O(D^C e^{-c_0\sqrt D})\), as in the integer
case. Subtract the continuous cost of the deleted cells.
Now (18) gives \(\gg (X/L)D^{-2}D^P\Phi_s(D)\).
This proves the two prime-row lower bounds and finishes
Theorem 1.

## Sources and scope

* [A] W. Aquila, [Fractional moments of the sharp Möbius divisor
  sum on integers and reflected primes](https://hexagonmath.org/pdf/2611.01098v1),
  v1, especially Sections 2–5, 7, 10, 11.4–11.5.
* [B] R. de la Bretèche and G. Tenenbaum,
  [Oscillations localisées sur les diviseurs](https://doi.org/10.1112/jlms/jdr058),
  J. London Math. Soc. 85 (2012), 669–693.
* [G] A. Granville, D. Koukoulopoulos and J. Maynard,
  [Sieve weights and their smoothings](https://arxiv.org/abs/1606.06781),
  Ann. Sci. Éc. Norm. Supér. 54 (2021), 1089–1177.
* [H] K. Henriot, Nair–Tenenbaum bounds uniform with respect
  to the discriminant, [corrected Theorem 5](https://doi.org/10.1017/S0305004114000280).
* Note 56, *The critical log-log factor for sharp Möbius divisor
  sums*, Sections 6–7, SHA-256
  540b1232bb864ee5b9c98c9fb1df6a4003d52a17439a57687c2c52ccb5410005.
  The sign construction in Section 5 here is different.

This is an estimate on one divisor sum. It does not supply
cancellation for the two-label pointwise B22 residual, and
is not a proof of Goldbach. No formal verification is claimed.

# Opposite signs at the absolute-mass endpoint of B22

**Research note 55.** 15 December 2026 UTC. AI-assisted paper
draft. We count actual weighted prime pairs, with the two product
signs kept separate, in a class of unmarked short labels. At the
square-root logarithmic cutoff, both masses have order at least
the target, for almost every allowed target. We give their leading
constant, a Gaussian transition as the cutoff moves, and the
sharp uniform threshold for discarding this class by absolute
values. The signed problem for every target is different.

## 1. Results

Take a large even integer \(n\). Put
\[
 L=\log n,\quad Q=\lfloor n^{1/3}\rfloor,\qquad
 U=\lfloor n^{1/16}\rfloor,\quad
 \alpha(a)=-\sum_{\substack{d\mid a\\d\le U}}\mu(d).
\]
All logarithms are natural unless otherwise specified.
Fix a squarefree integer \(g>1\), and \(0<\epsilon<1/4\). Use
\[
       L^\epsilon\le W\le L^{1-\epsilon},\quad Z=e^W,\qquad
       \prod_{\substack{p\mid a\\p\le Z}}p
         =\prod_{\substack{p\mid b\\p\le Z}}p=g .                \tag{1}
\]
Here and below \(p\) in a prime product denotes a prime. No
restriction on the exponents of the primes dividing \(g\) is
imposed. In particular \(g=2\) means both labels are even and
have no odd prime divisor at most \(Z\). In the physical sum
we need \(g\mid n\); assume this from now on. Use the full
original separated gate
\[
 n^{1/4}<a,b\le Q,\qquad
                |\log(b/a)|>(1+L)^{3/50}.                      \tag{2}
\]
Let \(x_+=\max(0,x)\) and set
\[
 \begin{split}
 T_\pm&=\sum_{\substack{(1),(2)\\ap+bl=n\\p,l>U\ {\rm prime}}}
          (\pm\alpha(a)\alpha(b))_+\,\log p\log l,\qquad P=T_+-T_- .
 \end{split}                                                    \tag{3}
\]
In sum subscripts, (1) and (2) denote the displayed label tests.
Let \(D^\Lambda,D^V\) be the corresponding signed deep sums:
\[
 D^R=\sum_{(1),(2)}\alpha(a)\alpha(b)
   \sum_{\substack{i,j>U\\ ai,bj\le n}}R(a,i)R(b,j)
      \int_{\mathbb T\setminus\mathcal W_n}
              e((ai+bj-n)\vartheta)\,d\vartheta ,
\]
where \(e(x)=\exp(2\pi i x)\), the circle has measure one, and
\(\mathcal W_n\) comprises the arcs around reduced fractions
of denominator \(s\le Q\) with radius
\(256Q\lfloor\log_2(n+2)\rfloor^2/(sn)\). The long weights are
\[
 R(a,i)=\Lambda(i)\quad\text{or}\quad
  (\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(i),
 \qquad d_a=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}
                                      \right\rfloor .
\]
Convolutions are Dirichlet convolutions. Offset zero is included.

Write \(\gamma\) for Euler's constant and \(\Phi\) for the
standard normal distribution function. Define
\[
 \begin{split}
 b_g(t)&=\sum_{e\mid g,\ e\le t}\mu(e),&
 J_g&=\int_1^g |b_g(t)|\,\frac{dt}t,\\
 B&=\log(L/W),&
 \Delta&=\frac{\log L-2B\log2}{(\log2)\sqrt{2B}},\\
 \mathfrak S(n)&=\prod_{p\mid n}\frac p{p-1}
            \prod_{p\nmid n}\left(1-\frac1{(p-1)^2}\right).
 \end{split}
\]
Thus \(J_2=\log2\), and for even \(n\),
\(1\ll\mathfrak S(n)\asymp n/\varphi(n)\ll\log L\).
All implied constants can depend on \(g,\epsilon\).

**Theorem 1.** Uniformly over (1), at every such target,
\[
 T_++T_-+|P|+|D^\Lambda|+|D^V|
                 \ll n\mathfrak S(n)\,\frac{L^2}{W^4}.          \tag{4}
\]
For some \(c,\theta,\kappa>0\), outside a **single** set of
\(O(N\exp(-c(\log N)^\theta))\) targets \(n\in[N,2N]\), uniformly
over (1) one has
\[
 \begin{split}
 T_\pm&=\frac{ e^{-4\gamma}J_g^2}{288\varphi(g)}
      n\mathfrak S(n)\,\frac{L^2}{W^4}
                   \big(\Phi(\Delta)^2+o(1)\big),\\
 |P|+|D^\Lambda|+|D^V|&\ll n\exp(-c L^\kappa).
 \end{split}                                                    \tag{5}
\]
The first formula is additive on the indicated scale when
\(\Phi(\Delta)\) tends to zero. It concerns the signs of the
**physical** sum, not a sign decomposition of either integral.

**Corollary 2.** At \(W=\sqrt L\), each physical sign has
asymptotic mass \(e^{-4\gamma}J_g^2 n\mathfrak S(n)/(288\varphi(g))\)
outside that exceptional set. For the test (1), the worst-target
absolute-mass threshold has a further factor:
\[
  W_*=\sqrt L\,(\log L)^{1/4},\qquad
        0<\limsup_{\substack{n\to\infty\\2\mid n,\ g\mid n}}
              \frac{\min(T_+,T_-)}{n}\bigg|_{W=W_*}<\infty .    \tag{6}
\]
At \(W/W_*\to\infty\), (4) gives \(o(n)\) for all the terms
at **every** target. For \(W=\sqrt L\) or \(W_*\) the labels
are unmarked on any of the fixed meshes in Note 50: no prime
dividing them has logarithm in any of the marking bands, which
range from \(L^{\varepsilon/8}\) to at most
\(L^{1/2-\varepsilon/8}\), for fixed \(0<\varepsilon<1\).
This is one class of unmarked labels, not all of them.

Indeed \(\Delta\to+\infty\) at both scales. For the lower bound
in (6) choose \(n\in[N,2N]\) divisible by all primes at most
\((\log N)^{\theta/2}\), taking \(\theta<1\). Their product is
\(\exp(O((\log N)^{\theta/2}))\), so not all such \(n\) can be
exceptional. For them \(\mathfrak S(n)\gg\log L\) by Mertens'
theorem. The upper bounds follow from (4).

## 2. Positive line bounds

Factor \(a=Hy,\ b=Kv\), with
\[
 \operatorname{rad}(H)=\operatorname{rad}(K)=g,\quad
 P^-(yv)>Z,\quad h=(H,K),\quad r=H/h,\quad s=K/h .
\]
Here \(P^-\) denotes least prime, \(P^-(1)=\infty\);
\((H,K)\) and \([H,K]\) denote gcd and lcm. The short weights
have the exact form
\[
 \alpha(Hy)=-\sum_{\substack{d j=y\\ U/g<d\le U}}
                         \mu(d)b_g(U/d).                        \tag{7}
\]
This uses \(b_g(t)=0\) for \(t\ge g\). We shall also use
nonnegative weights bounded by a constant times the number of
these factorizations, imposing extra conditions if desired.
If \(y\asymp A/H\), \(n^{.24}\le A\le n^{.35}\) and
\(H\le n^{.01}\), the sum of any of these absolute weights
over rough \(y\) is
\[
                     \ll A/(HW^2).                             \tag{8}
\]
Indeed both \(d\) and \(j\) have logarithms comparable with
\(L\), so count rough integers on each side by Note 54 (9).
Throughout one can change the fixed constants defining a dyad.

We record the physical line estimate carefully, to avoid a
spurious extra factor of \(n/\varphi(n)\). Necessarily \(h\mid n\);
write \(m=n/h\). For \((y,v)=1\), the coefficients \(ry,sv\)
are coprime. The sum of \(\log p\log l\) over the solutions of
\[
                   ryp+svl=m,\qquad p,l>U\ {\rm prime}
\]
is at most
\[
             C_g\,\frac{n\mathfrak S(n)}{[H,K]\,y v}.            \tag{9}
\]
To see this, the progression parameter varies in an interval
of length at most \(M=n/([H,K]yv)=n h/(ab)\), which is
\(\gg n^{.30}\) throughout the label ranges just specified.
Sieve the two linear forms by primes \(\lambda\le n^{1/1000}\).
Each prime forbids two residue classes unless it divides
\(2m r s y v\), when we may use one. More precisely, if it
divides neither coefficient the two roots coincide exactly
when it divides \(m\); if it divides one coefficient the other
form still gives one root. If all classes are forbidden there
are no pairs.

For clarity, the elementary upper-bound sieve here costs
\(O(M\prod_\lambda(1-\nu_\lambda/\lambda)+n^{.08})\)
for the unweighted count, where \(\nu_\lambda\in\{1,2\}\)
are the numbers used. One proof is to take Selberg's square
with level \(D=n^{.01}\). For squarefree products of sieving
primes set \(f(d)=\prod_{\lambda\mid d}\frac{\nu_\lambda}{\lambda}\),
\(w(d)=\prod_{\lambda\mid d}\frac{\nu_\lambda}{\lambda-\nu_\lambda}\)
and \(G=\sum_{d\le D}w(d)\) on this support. Use coefficients
\(\xi_d\) supported there with
\[
 \sum_{\substack{d\le D\\u\mid d}}\xi_d f(d)
                   =\mu(u) w(u)/G,\qquad u\le D .
\]
Inversion gives \(\xi_1=1,\ |\xi_d|\le1/f(d)\le d\).
Expanding \(\sum_{d,e}\xi_d\xi_e f([d,e])\) via
\(1/f((d,e))=\sum_{u\mid(d,e)}1/w(u)\) gives \(1/G\).
Rounding errors are bounded by
\(O(\sum_{d,e\le D}de\, [d,e])=O(D^6)\). Under the full
product measure proportional to \(w(d)\),
\(\mathbb E\log d\le 2\sum_{\lambda\le n^{1/1000}}
(\log\lambda)/\lambda\le .003L\); hence \(G\) captures at least
half the full product. Finally that sieve product is
\(\ll L^{-2}\mathfrak S(n)\): the primes dividing \(rs\)
are fixed and the primes of \(yv\) contribute
\(\exp(O(L/Z))\) at most. Restore the logarithms to get (9).

The case \(t=(y,v)>1\) costs \(O(n L^C e^{-W})\) in total.
Indeed \(t\mid n,\ P^-(t)>Z\); bound the weighted pair count
by \(O(nL^2 t/([H,K]yv))\) without sieving, majorize both
weights by \(O_g(\tau(y)),O_g(\tau(v))\), and sum over
multiples of \(t\), using \(\tau(tu)\le\tau(t)\tau(u)\).
Then use
\(\sum_{t\mid n,\ t>1,\ P^-(t)>Z}\tau(t)^2/t\ll L e^{-W}\)
by the Euler product. Also
\[
                \sum_{H,K} [H,K]^{-1/2}\ll_g1                  \tag{10}
\]
by geometric series. Thus \(H\) or \(K>R\) may be discarded
at cost \(O(nL^C R^{-1/2})\), even by the unsieved estimate
and divisor bounds. For the remaining labels with
\(H,K\le n^{.01}\), sum (9) and (8) over \(O(L^2)\) pairs
of dyads. This proves (4) for the physical terms.
For the deep sums and throughout the note, Theorem 1 of Note 53
with \(\rho=1-\epsilon\) and \(\mathcal S=\{p:p\le Z\}\)
gives, at every such even \(n\),
\[
       |D^\Lambda-P|+|D^V-P|\ll n\exp(-c L^\epsilon).            \tag{11}
\]
Indeed (1) is a union of exact cells and (2) uses just two
intervals in \(\log(b/a)\).

## 3. Which divisor incidences count?

Work henceforth in \(N\le n\le2N\), \(X=\log N\). Define
\[
       Y_0=\exp(X/(\log X)^4),\qquad
       \omega_0(j)=\#\{p\mid j:Z<p\le Y_0\}.
\]
Let \(\Omega\) count prime factors with multiplicity.
On the rough \(y\) of Section 2 introduce the nonnegative proxy
\[
  A(y)=\sum_{\substack{dj=y\\ U/g<d\le U}} |b_g(U/d)|
      {\bf1}_{(\Omega(d)+\omega_0(j))\log 2<\log X}.            \tag{12}
\]
We claim, uniformly for \(n^{.23}\le Y\le n^{.35}\),
\[
 \sum_{\substack{Y\le y<2Y\\P^-(y)>Z}}
                \big||\alpha(Hy)|-A(y)\big|=o(Y/W^2).           \tag{13}
\]
The same proof applies with either end of this \(Y\)-range
changed by a constant factor.

First use the test \(E(y)=\Omega(y)\log2-\log X<0\) instead.
The tuples \((d,j)\) in the sum lie in
\[
       U/g<d\le U,\qquad Y/U\le j\le 2gY/U ,
                 \qquad P^-(dj)>Z .
\]
This is a product of two fixed-proportion intervals of the
type in Note 54, with \(\asymp Y/W^2\) points. Its two sides
are disjoint and their logarithms are comparable with \(X\).
Replacing the logarithm of the largest log side by \(\log X\)
changes the centering in that note by \(O(1)\). Enlarge its
allowed range of \(W\) by using \(\epsilon/2\) in place of
\(\epsilon\). Put \(T=(\log X)^{1/3}\).

* For \(E(y)<-T\), the second bound of Note 54 (2) shows that
  only \(o(Y/W^2)\) tuples can have another representation in
  the box: the swapped tuple cannot be in this box. At a unique
  representation, the two absolute weights agree if \(y\) is
  squarefree. The nonsquarefree \(y\) cost \(o(Y/W^2)\)
  even with any fixed power of \(\tau(y)\), since their number
  is \(O(Y/Z)\), by summing over square divisors \(p^2,\ p>Z\),
  and fixed divisor moments are bounded on average by powers of
  \(X\).
* For \(|E(y)|\le T\) the number of tuples is \(o(Y/W^2)\)
  by the central limit theorem in Note 54 (26), since
  \(B\gg\log X,\ T=o(\sqrt B)\). This use is uniform even
  for moving centers by continuity of the normal cdf.
* For \(E(y)>T\) the number of rough **integers** is
  \(O(Y e^{-T}/W^2)\) by Note 54 (11) with weight \(2^{\Omega(y)}\):
  its sum is \(O(Y X/W^2)\). The square sum of (7) is
  \(\ll (Y/W^2)(\log X)^C\) by Note 49 (6), second line at
  \(v=1\). Indeed, partition the \(d\)-range into the finitely
  many constant-value intervals of \(b_g(U/d)\). Each is a
  fixed-ratio window; a log width smaller than \(\log2\)
  can be expressed by subtracting two windows of widths at
  least \(\log2\) with common lower endpoint. The scales
  \(\log U\sim X/16,\ \log Y\ge .23L-O(1)\) give the required
  margins. The nonsquarefree contribution is again negligible.
  Cauchy's inequality gives \(o(Y/W^2)\) for the absolute mass
  here.

Finally the mean of \(\Omega(j)-\omega_0(j)\) in the box is
\(O(1+\log\log X)=o(T)\) by the argument of Note 54, Section 6:
up to the square root of the side, use its rough counting
estimate for multiples and Mertens, above it there is at most
one distinct prime, and the repeated copies cost \(O(1)\).
The power 4 instead of 2 in the definition of \(Y_0\) only
changes a constant in this bound. Markov's inequality and the
middle case now restore (12), proving (13). The elementary
divisor moment bound used here and below follows from
\(\tau(u)^j\le\tau_{2^j}(u)\) with \(\tau_k\) the ordered
\(k\)-fold divisor function.

By (8)–(10), replacing both absolute weights in \(T_++T_-\)
by (12) therefore costs
\[
                    o(n\mathfrak S(n)L^2/W^4)                  \tag{14}
\]
for **every** target. We keep the exact formula (7) in \(P\).
For (14) and below we may discard \(H\) or \(K\) exceeding
\(\exp(X^\kappa)\), where we fix
\[
                 \theta=\epsilon/4,\qquad \kappa=\epsilon/8,
\]
using the tail estimate following (10).

## 4. Freezing and the minor intervals

We give the averaging argument in detail because the cutoff and
labels depend on the target. In both calculations a single side
has the form
\[
 \begin{split}
  C(y)&=\sum_{\substack{d j=y,\ U/g<d\le U\\P^-(d)>Z}}
                  w(d) f_d(j),\\
  w(d)&=-\mu(d)b_g(U/d),\qquad
        f_d(j)={\bf1}_{P^-(j)>Z} \qquad\text{(signed)},\\
  w(d)&=|b_g(U/d)|,\qquad f_d(j)={\bf1}_{P^-(j)>Z}
      {\bf1}_{(\Omega(d)+\omega_0(j))\log2<\log X}
                                      \quad\text{(absolute proxy)} .
 \end{split}                                                    \tag{15}
\]
In particular we extend by zero to nonrough integers.
Freeze \(\log U,W\) on a grid of spacing
\[
           \eta=e^{-X^\kappa}\ \text{(signed)},\qquad
           \eta=X^{-30}\ \text{(proxy)}.
\]
Use the same spacing for a partition of \(\log a,\log b\)
into half-open intervals covering their possible ranges. Retain
only complete rectangles inside (2), taking all boundary
rectangles as an error. Endpoint ties do not affect the bounds.
There are \(e^{O_g(X^\kappa)}\) possible ordered tests and
rectangles in total in the signed case and only \(X^{O_g(1)}\)
in the proxy case. Here \(H,K\) range over at most \(X^{O_g(1)}\)
choices, since they have fixed prime support.

Here are explicit error estimates. For a single label dyad
with \(y\asymp Y=A/H\) as in (13), moving \(\log U\) changes
\(d\) or \(b_g(U/d)\) only for \(d\) in finitely many strips
of logarithmic width \(O_g(\eta)\); bounding \(j\) trivially
costs \(O_g(Y(\eta+1/U))\) tuples. A change in \(W\) requires
a prime divisor of \(y\) in the corresponding strip for \(Z\).
That strip has reciprocal sum \(O(\eta+1/Z)\) by counting all
integers. Cauchy and \(\sum_{y\le2Y}\tau(y)^2\ll YX^3\)
bound the change in total weight by
\(O_g(Y X^{3/2}(\eta+1/Z)^{1/2})\). For a boundary strip
in a single label of logarithmic width \(O(\eta)\), count
\(j\) trivially for each \(d\), giving \(O_g(\eta Y+U)\)
tuples. For either sloping boundary in (2), fix the other
label first and use the same bound. Combine these estimates
with (8), (9), (10), using the smaller roughness cutoff in
the common-divisor error when necessary. Thus all the freezing
errors combined are \(O(n e^{-cX^\kappa})\) or
\(o(n\mathfrak S(n)L^2/W^4)\), respectively, before summing
individual rectangle estimates. The frozen version of (1)
may extend \(W\) past the endpoints by \(O(\eta)\), harmless
since all elementary estimates have room in their exponents.
In the prime range replace \(p,l>U\) by \(p,l>N^{.3}\).
The removed terms are \(O(N^{.66+o(1)})\): if \(p\) is small
there are at most \(O(N^{.65})\) choices of \(a,p\), and then
at most \(\tau(n-ap)\) possibilities on the other side.

Consider a retained rectangle, with first label interval
\(A_0<a\le A_1\) (either choice of endpoints is allowed) and
\(A_1/A_0=e^\eta\); similarly for the second. Assume
\(h\mid n\), as otherwise it contributes nothing. For the
first side form
\[
    S_1(\alpha)=\sum_{A_0<Hy\le A_1} C(y)
     \sum_{N^{.3}<p\le 2N/A_0\ {\rm prime}}\log p\ e(ryp\alpha).
                                                                    \tag{16}
\]
Use \(K,s\) for \(S_2\). The integral of
\(S_1 S_2 e(-m\alpha)\) over the circle is precisely the
rectangle count: the upper prime cap is automatic on the
equation. These sums are independent of \(m\) once the grid
choices are made.

Put \(K_0=\exp(X^\theta)\) and take the disjoint major intervals
\[
             \alpha=u/q+\beta,\quad q\le K_0,\quad
         (u,q)=1,\qquad |\beta|\le 2K_0/N
\]
on the circle. Off them,
\[
   |S_1|\ll N X^C K_0^{-1/2},\qquad
            \int_{\mathbb T}|S_2|^2\ll N X^C .                  \tag{17}
\]
Indeed Dirichlet approximation with denominator bound
\(\lfloor N/K_0\rfloor\) gives \(K_0<q\le N/K_0\) and
\(|\alpha-u/q|\le1/q^2\). On putting \(a'=a/h=ry\),
the coefficients in the first sum have squared norm
\(O(A_0 X^C)\) by the divisor bound. Cauchy in the prime
variable, extending the unweighted square to every integer
up to \(2N/A_0\), gives
\[
 |S_1|^2\ll N X^C
 \left(\frac N{A_0}+
    \sum_{1\le d\le 2A_0}
                  \min(N/A_0,\|d\alpha\|^{-1})\right).
\]
The parenthesis is
\(O((1+A_0/q)(N/A_0+q\log(2q)))\), by grouping in runs of
length at most \(q/2\) with spacing \(\ge1/(2q)\).
This proves the first bound. For the second use Parseval:
at frequency \(x\ll N\) the coefficient is bounded by
\(O_g(X\tau(x)^2)\). Bessel's inequality gives
\(O(N^3 X^C/K_0)\) for the sum of the squared minor integrals
over \(m\). Except for \(O(N K_0^{-1/2})\) targets they
are each \(\ll N K_0^{-1/8}\), simultaneously for all the
frozen choices and rectangles, by a union bound. For fixed
\(H,K\), the map \(n\mapsto m\) on multiples of \(h\) is
injective, so no change of scale is needed in this count.

## 5. The free cofactor on the major intervals

No estimate for primes in progressions with growing modulus
is needed. Expand only the cofactor \(j\) of (15):
\[
 f_d(j)=\sum_{t\mid j} c_t(d),\qquad
 \rho_d=\sum_t c_t(d)/t .
\]
By inclusion-exclusion \(c_t\) is supported on squarefree
products of primes at most \(Z\) in the signed case or at most
\(Y_0\) in the proxy case. Indeed the restrictions depend only
on the set of prime divisors in that finite list.
We have \(|c_t(d)|\le2^{\omega(t)}\), with \(\omega\) counting
distinct prime factors. For \(p\le Z,\ p\nmid t\), we have
\(c_{pt}(d)=-c_t(d)\) because \(f_d\) vanishes on multiples
of \(p\). Thus for \(q\le K_0<Z,\ q'=q/(q,r)\),
\[
         \sum_{t:\ q'\mid t}\frac{c_t(d)}t
                          =\frac{\mu(q')}{\varphi(q')}\rho_d .   \tag{18}
\]
This also gives zero for nonsquarefree \(q'\).
The number \(\rho_d\in[0,1]\) is the product probability of
passing the tests on \(j\) when prime presences are independent
with probabilities \(1/p\).

Use a temporary truncation \(\omega(t)\le M\), with
\(M=\lfloor X^\theta\rfloor\) (signed) or
\(M=\lfloor(\log X)^2\rfloor\) (proxy). Then \(t\le N^{o(1)}\)
in both cases. For squarefree \(q'\), the omitted tail obeys
\[
     \sum_{\substack{q'\mid t\\\omega(t)>M}}
              \frac{|c_t(d)|}{t}
            \ll 2^{-M} X^C \frac{4^{\omega(q')}}{q'} .           \tag{19}
\]
Use \(2^{-M}4^{\omega(t)}\) and Mertens' theorem. The tail is
zero for other \(q'\).

First replace (16) by its truncation. For \(q'=1\), (19)
bounds the sum of absolute frequency-coefficient errors by
\(O(NX^C2^{-M})\): count \(j\le A_1/(Hd)\) divisible by
\(t\) using the quotient, sum \(1/d\) and the prime weights.
At any frequency \(x\ll N\), the full and truncated coefficients
are \(\ll X\tau(x)^4\), since
\(\sum_{t\mid j,\ t\ {\rm squarefree}}2^{\omega(t)}
=3^{\omega(j)}\le\tau(j)^2\).
Interpolation of the \(\ell^1\) and \(\ell^4\) bounds gives
\(O(\sqrt N X^C 2^{-M/3})\) for the \(\ell^2\) error, by the
divisor moment estimate. Thus by Parseval and Cauchy the error
on the union of major intervals in the product integral is
\[
                 O(N X^C 2^{-M/3})                              \tag{20}
\]
per rectangle. In particular, we do not multiply the proxy
tail by the number of major intervals.

For fixed retained \(d,t,p\), the sum over \(j\) divisible
by \(t\) at \(u/q+\beta\) equals
\[
 {\bf1}_{q'\mid t}\frac1t
          \int_{A_0/(Hd)}^{A_1/(Hd)} e(rdp v\beta)\,dv
                       +O(q(1+K_0)).
\]
Indeed \(d,p\) are coprime to \(q\). If the rational additive
character is nontrivial its partial sums are \(O(q)\), and the
phase has variation \(O(K_0)\). Otherwise replace the sum by
the integral with the same variation bound. Summing the errors
costs \(O(N^{.84})\), since \(d\ll N^{1/16}\),
\(p\ll N^{.76}\), and both the range and weights of retained
\(t\) are \(N^{o(1)}\). Their integrated cost against the
other side and one another is \(O(N^{.9})\) by the total
length \(O(K_0^3/N)\) and the bound \(O(N X^C)\) for either
truncated sum.

In the integral put \(x=rdp v\), and write
\[
 \begin{split}
 V_1(\beta)&=\sum_{N^{.3}<p\le2N/A_0\ {\rm prime}}
      \frac{\log p}{p}\int_{A_0p/h}^{A_1p/h}e(x\beta)\,dx,\\
 B_1&=\sum_{\substack{U/g<d\le U\\P^-(d)>Z}}
                         \frac{w(d)}d\rho_d .
 \end{split}
\]
Both sides use the same \(B_1\) here, but we write \(B_2\)
on the other side. In particular
\[
                  |V_i(\beta)|\ll X\min(N,|\beta|^{-1}).
\]
Use (18) to extend the \(t\)-sum. The resulting model for
the first side is
\[
              \frac{\mu(q')}{r\varphi(q')}\, B_1 V_1(\beta).    \tag{21}
\]
By (19), \(1/(r q')\le1/q\), the model extension costs at most
\(2^{-M}X^C 4^{\omega(q)} |V_1(\beta)|/q\) pointwise.
The model itself is bounded by the same expression without
\(2^{-M}\), since \(q'/\varphi(q')\le 2^{\omega(q')}\).
In the product integral the extension errors therefore cost
\(\ll N X^C 2^{-M}\), by summing over at most \(q\)
numerators at each \(q\) and using
\(\sum_{q\le K_0}16^{\omega(q)}/q\ll X^C\). Again this works
with only \(M=\lfloor(\log X)^2\rfloor\) for the proxy.

## 6. Evaluation of the three factors

**Arithmetic weights.** Write
\(\pi_Z=\prod_{p\le Z}(1-1/p)\). In the signed case
\(\rho_d=\pi_Z\), and
\[
                   B_i\ll \exp(-c X^\epsilon).                 \tag{22}
\]
In fact it suffices to estimate interval sums of
\(\mu(d){\bf1}_{P^-(d)>Z}/d\) in \((U/g,U]\). The numerator
is the convolution of \(\mu\) with the indicator of integers
all of whose prime factors are at most \(Z\). For this smooth
factor \(t\le\sqrt U\) use the classical
\(\sum_{j\le x}\mu(j)\ll x\exp(-c\sqrt{\log x})\) and
partial summation at the remaining endpoints, then
\(\sum 1/t\ll W\) on the smooth support. For larger \(t\)
the smooth harmonic tail is
\(O(X^C\exp(-c X/W))\) by Rankin's inequality at \(1/W\),
since \(p^{1/W}\le e\) on the Euler product and Mertens
bounds it by \(X^C\). These estimates also apply to the
slightly frozen parameters.

For the proxy,
\[
             B_i=\frac{e^{-2\gamma}J_g}{W^2}
                            \big(\Phi(\Delta)+o(1)\big).         \tag{23}
\]
Indeed \(\rho_d\) is \(\pi_Z\) times the probability of the
test in (12), with \(\omega_0(j)\) replaced by an independent
sum of Bernoulli variables of parameters \(1/p\) for
\(Z<p\le Y_0\). Its mean and variance are each
\(B+O(1+\log\log X)\), by Mertens, and the standardized sum
has a normal limit by the bounded summand central limit theorem.
For \(d\) rough in any fixed subinterval of \((U/g,U]\) in
the ratio \(d/U\), the same centering and scaling \(B,\sqrt B\)
give a standard normal limit for \(\Omega(d)\) by Note 54,
Section 6, in one coordinate. This persists for weight \(1/d\)
by partitioning the fixed ratio interval into smaller fixed
intervals and approximating \(U/d\) by step functions. The
total harmonic mass on such an interval is \(\pi_Z\) times
its logarithmic width plus \(o(1/W)\) by Note 54 (9).
Independence gives the combined standardization
\(2B,\sqrt{2B}\); convergence of distribution functions is
uniform because the limiting law is continuous. Replacing
\(\log X\) in the threshold by \(\log L\), or replacing
the frozen \(W\) by the original one, shifts the normalized
threshold by \(o(1)\). Sum over the finitely many constant
pieces of \(|b_g|\) and use Mertens' product theorem. This
proves (23) uniformly, also at moving \(\Delta\).

**Real volume.** On multiplying the two models and summing
over reduced numerators, the rectangle main term is
\[
 \frac{B_1 B_2}{rs}
  \sum_{q\le K_0}\frac{c_q(r)c_q(s)c_q(m)}{\varphi(q)^2}
       \int_{-2K_0/N}^{2K_0/N}
                 V_1(\beta)V_2(\beta)e(-m\beta)\,d\beta ,       \tag{24}
\]
where from now on \(c_q(x)\) denotes a Ramanujan sum, not
the cofactor coefficients in (18). This follows from
\(c_q(r)/\varphi(q)=\mu(q')/\varphi(q')\) and the reality of
\(c_q(m)\). Only squarefree \(q\) survive because \((r,s)=1\).
Consequently \(|c_q(r)c_q(s)|\le g\) for those \(q\) and the
absolute partial series is \(O_g(X^C)\), using
\(|c_q(m)|\le q\). Extending the integral costs
\(O(N X^C/K_0)\) in (24).

The extended integral is the convolution at \(m\) of the two
densities, the first of which equals
\[
 v_1(x)=\sum_{\substack{N^{.3}<p\le 2N/A_0\ {\rm prime}\\
                         A_0p/h<x\le A_1p/h}}\frac{\log p}{p}.
\]
For \(N^{.90}\le x\le m\), the prime range collapses to
the interval between \(hx/A_1\) and \(hx/A_0\):
all these primes exceed \(N^{.3}\) and the cap is automatic.
By the classical prime number theorem with exponential
error and partial summation,
\(v_1(x)=\eta+O(e^{-c\sqrt X})\), with any endpoint
convention. Throughout, \(v_i(x)\ll X\).
Fourier inversion, or Plancherel and translation, therefore
gives the real integral as
\[
                     m\eta^2+O(N e^{-c\sqrt X}).                \tag{25}
\]
The two end pieces of length \(N^{.90}\) are absorbed here.
This calculation uses an additive error, not a relative prime
number theorem on microscopic intervals.

**Local factors.** The absolute tail past \(K_0\) of the series
in (24) has mean
\[
     \ll_g \sum_{q>K_0}\frac{\tau(q)}{\varphi(q)^2}
                            \ll K_0^{-1+o(1)}
\]
over integers \(1\le m\le 2N\), since
\(|c_q(m)|\le\sum_{u\mid q,\ u\mid m}u\).
For each \(m\) it converges absolutely by the same inequality
and a sum over \(u\mid m\). By Markov and the previous union
bound we may extend the series with error \(O(K_0^{-1/3})\)
except for \(O(N e^{-c X^\theta})\) targets, simultaneously
for all the required \(H,K\). Its product is
\[
   \mathcal S(r,s,m)=\prod_p
              \left(1+\frac{c_p(r)c_p(s)c_p(m)}{(p-1)^2}\right).
                                                                    \tag{26}
\]
It vanishes if \((rs,m)>1\), and otherwise is
\(\mathfrak S(rsm)\), including zero for odd \(rsm\).
It is \(O_g(\mathfrak S(n))\) in all cases, since the only
primes at which the local factors can differ are those
dividing the fixed integer \(g\).

## 7. Restoring the full gate and all exponents

In the signed case, (22) and the estimates above give
\(P\ll n e^{-c L^\kappa}\) off the stated exceptional set:
the number of rectangles and grid choices is
\(\exp(O_g(X^\kappa))\), while the per-rectangle savings in
(17), (20), (22), (24) and (25) have strictly larger exponents.
The freezing and large-\(H,K\) costs were taken just once.
Apply (11) to obtain the signed part of (5).

In the proxy case the number of rectangles and other choices
is polynomial in \(X\), so (20) and the other absolute errors
are negligible. The logarithmic area of (2), up to the omitted
boundary rectangles, is
\[
             (L/12)^2+O(L^{1+3/50}) .
\]
For fixed \(H,K\) the main term of (24)–(25) per rectangle
is \(n B_1 B_2\eta^2\mathcal S(r,s,m)/[H,K]\). Thus the
uniform \(o(1)\) in (23) is summed with the area weights,
not with an unweighted count of rectangles. Restore all
\(H,K\) in the main term using (10). It remains to evaluate
\[
       \sum_{\substack{\operatorname{rad} H=\operatorname{rad} K=g\\
                         h=(H,K)\mid n}}
         \frac{\mathcal S(H/h,K/h,n/h)}{[H,K]}
                         =\frac{\mathfrak S(n)}{\varphi(g)} .    \tag{27}
\]
Indeed fix \(p\mid g\) and put \(v=v_p(n)\ge1\).
For exponents \(i,j\ge1\) in \(H,K\), the nonzero terms can
occur only at \(i=j\le v\) or
\(\min(i,j)=v<\max(i,j)\). Their combined local factor is
\[
   \frac p{p-1}\sum_{i=1}^{v-1}p^{-i}
     +p^{-v}\left(1-\frac1{(p-1)^2}\right)
     +\frac{2p}{p-1}\sum_{j>v}p^{-j}
                   =\frac p{(p-1)^2}.
\]
This works also at \(2\), with the middle term zero.
For the other primes the factor is unchanged, proving (27).

Combining (14), (23)–(27) gives the first line of (5) for the
sum of the signs with 144 instead of 288. Their difference
is \(P\), already estimated. This completes the proof.

## Inputs and distinctions

* Note 49, *Signed divisor windows on rough integers*, second
  square bound (6) at unit tilt, SHA-256
  fdbc415f6d903547d6124e20bf120306ceaaf0148ccb8735dd1e3b4dfb8f6cdd.
  Related inputs and approaches include K. Ford,
  [Rough integers with a divisor in a given interval](https://arxiv.org/abs/1901.02548)
  for unsigned existence, Granville, Koukoulopoulos and Maynard,
  [Sieve weights and their smoothings](https://arxiv.org/abs/1606.06781),
  and W. Aquila, [Fractional moments of the sharp Möbius divisor
  sum on integers and reflected primes](https://hexagonmath.org/pdf/2611.01098v1).
* Note 54, *The information in an integer product*, (2), (9),
  (11) and Section 6, SHA-256
  d2e9810dcdb0b95eed8288b398e29880cb876c8a60034bdee4a4eaaf21e3380e.
  Its release uses \(8L\) in place of \(4L\) as the harmless
  upper bin endpoint in Sections 3–4. See also
  [Mastrostefano](https://arxiv.org/html/2005.04663v2),
  Sections 4.2 and 5, for the ordinary two-slot collision
  argument and its relationship to multiplicity.
* Note 53, *Exact small-prime profiles inside the B22 deep sums*,
  Theorem 1, SHA-256
  0c361573ada7d91c076918c7cc2805c65675950439e53456ceb597add253b3ff.
  Its signed transfer alone is needed for the deep sums. Note 50,
  *Least-prime strata and a sharp absolute-mass obstruction in B22*,
  SHA-256
  fd905d8b6565f9ce0f784d940449946ad8185ceadfc6720a9ad6788b5de34c09,
  proved exponent-level lower bounds for both signs but not
  this endpoint. The marked-row argument of the
  [balanced proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794)
  and the [separated split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)
  are prior. Neither the marking theorem nor an unproved
  critical-line hypothesis is used to count the signs here.
* This paper argument does not establish the full all-target
  signed B22 estimate and has not been formalized in Lean.

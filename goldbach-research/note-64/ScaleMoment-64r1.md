# A scale-weighted mean square for the signed B22 integrals

**Research note 64.** 15 December 2026 UTC. AI-assisted paper draft.
Using the external primitive Dirichlet critical-line theorem [D],
we obtain a quadratic variation bound allowing the weight
\((ab)^{1/8}\) inside the signed sums. For both original separated
integrals this removes the arbitrary small power loss at \(19/8\)
and saves a stretched exponential in the logarithm. This is
not a fixed-power improvement at that exponent. Both physical
cutoffs and the original moving arcs are retained. We do not
prove pointwise cancellation or a new exponent for ordinary
binary Goldbach.

## 1. Result and normalizations

Let \(N\) be a sufficiently large integer, \(L=1+\log N\).
Write \(X\preceq Y\) for \(X\ll L^C Y\) with some fixed
\(C\), which may change. It never absorbs \(N^\epsilon\).
Constants may depend on all fixed complexity bounds below.
Write \(e(x)=\exp(2\pi i x)\), use probability measure on
the circle and denote distance to the nearest integer by
\(\|x\|\). For integers \(N\le n\le2N\) put
\[
 \begin{split}
 U_n&=\lfloor n^{1/16}\rfloor,\quad Q_n=\lfloor n^{1/3}\rfloor,
 \quad\gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n,\\
 P_n&=U_n\lfloor n^{111/256}\rfloor,\quad
 d_{n,a}=\lfloor\sqrt{P_n/a}\rfloor,\qquad
 \rho_n=\exp((1+\log n)^{3/50}).
 \end{split}
\]
Let \(J_n\) indicate the complement of arcs of radius
\(\gamma_n/q\) about every reduced \(r/q\bmod1,\ q\le Q_n\).
At \(n^{1/4}<a,b\le Q_n\) take independent choices \(R,R'\)
from the weights
\[
 R_n(a,k)=\Lambda(k),\qquad
 R_n(a,k)=(\mu_{>d_{n,a}}*\Lambda_{>d_{n,a}}*{\bf1})(k).
\]
Here \(\Lambda,\mu,\tau\) denote the von Mangoldt, Möbius
and divisor functions, \(*\) is Dirichlet convolution, and
\({\bf1}\) is constant one. Both truncations are strict.
Put
\[
 T_n(a,b)=\sum_{\substack{k,l>U_n\\ ak,bl\le n}}
   R_n(a,k)R'_n(b,l)
       \int J_n(\theta)e((ak+bl-n)\theta)d\theta.                 \tag{1}
\]
The offset zero is included.

A record on label \(a\) consists of an interval of target integers,
a complex coefficient \(u_{a,i}\) and a real vector \(x_{a,i}\)
in fixed dimension \(h\). On \(b\) use its own list, with
\(v_{b,j},y_{b,j}\). Assume, with fixed \(C_0\ge1\):

* The sums of absolute coefficients over a label's records
  are at most \(L^{C_0}\tau(a)^{C_0}\) and \(L^{C_0}\tau(b)^{C_0}\)
  respectively. There are polynomially many records.
* In each coordinate the distinct possible values of \(x+y\)
  lie in \([-C_0L,C_0L]\) and have spacing at least \(N^{-C_0}\).

Lists can depend on \(N\). At \(n\) the records whose intervals
contain \(n\) are active. For a box \(B\) (a product of intervals
with arbitrary endpoint conventions) and \(t=0,1/8\), set
\[
 Y_{n,t}(B)=\sum_{n^{1/4}<a,b\le Q_n}(ab)^t T_n(a,b)
   \sum_{\substack{\text{active records }i,j\text{ on }a,b\\
                     x_{a,i}+y_{b,j}\in B}} u_{a,i}v_{b,j}.      \tag{2}
\]
Let \(m_n(B)\) be the least \(ab\) among the record pairs
admitted in (2), without requiring \(T_n(a,b)\ne0\).
Omit empty boxes.

**Theorem 1.** With [D], for either value of \(t\),
\[
 \sum_{N\le n\le2N}\sup_{\mathcal B_n}
        \sum_{B\in\mathcal B_n} m_n(B)^{1/4-2t}
                             |Y_{n,t}(B)|^2\preceq N^{5/2}.      \tag{3}
\]
Use arbitrary finite families of pairwise disjoint boxes in
the ambient space, independently at every target.
This is quadratic variation, not absolute variation.

For each \(d\mid a\) take coefficient \(-\mu(d)\) active
for \(n\ge d^{16}\); similarly \(f\mid b\). Thus the
full short weight is
\(\alpha_n(a)=-\sum_{d\mid a,\ d\le U_n}\mu(d)\).
Use the six coordinates
\[
       (\log a,\log b,\log d,\log f,\log(ab),\log(b/a)).
\]
The spacing follows from integer cross products.
The separated gate \(\max(a,b)>\rho_n\min(a,b)\) uses two
disjoint ratio intervals; the balanced gate uses their complement.
Write \(F,V\) for the separated sums at \(t=0\) with both sides
respectively von Mangoldt and bilateral Vaughan, and \(B_0\)
for the corresponding balanced von Mangoldt sum. Then
\[
 \begin{split}
   \sum_{N\le n\le2N}(|F(n)|^2+|V(n)|^2)
          &\preceq N^{19/8}\exp(-L^{3/50}/4),\\
   \sum_{N\le n\le2N}|B_0(n)|^2&\preceq N^{19/8}.                \tag{4}
 \end{split}
\]
Indeed \(ab>N^{1/2}\), improved to \(ab>N^{1/2}\exp(L^{3/50})\)
for separated pairs. The same saving holds on disjoint boxes
all of whose active pairs are separated. At the other end,
on boxes with both labels comparable to \(N^{1/3}\), the
unweighted bound costs only \(N^{7/3}\) times a power of \(L\).

One may include the actual nonzero amplitudes
\(\log|\alpha_n(a)|,\log|\alpha_n(b)|\) and their sum as
coordinates, for instance to test the product. Subdivide
each record interval at each change of its label's short
weight and discard zero-amplitude intervals for this use.
There are at most \(1+\tau(a)\) pieces per original record,
and spacing again follows from integer bounds. This gives
the full-divisor amplitude tests, not arbitrary target-dependent
masks. In particular no such encoding of marking via
\(p\nmid n\) is asserted here.

The lattice method is from Zhou, Zou, Yang, Miao and Yang [Z].
Our logarithmic budget uses simultaneous orthogonality over
all gcd classes at a fixed denominator, then a divisor layer
estimate on the same wave as in the large-value count.

## 2. Local estimates

Write
\[
 \lambda(\theta)=\min_{s\ge1}(s+N\|s\theta\|),\qquad
 \mathfrak d=\{\theta:\lambda(\theta)\ge N^{1/3}/10\}.
\]
On dyads \(a\in[A,2A),\ k\in[P,2P)\), where
\(N^{1/4}/2\le A\le2N^{1/3},\ X=AP\le2N\), consider
\[
 S(\theta)=\sum_{\substack{a,k\text{ in their dyads}\\
                         k\in I,\ ak\in K}}
                          u_a\Lambda(k)e(ak\theta),              \tag{5}
\]
for intervals \(I,K\), \(K\subset[1,2N]\) and
\(|u_a|\le L^{C_0}\tau(a)^{C_0}\), allowing zeros.
We use for each fixed \(C\ge0\)
\[
 \sum_{m\le x}\tau(m)^C\ll_C x(1+\log x)^{O_C(1)},\qquad
 \sum_{m\le x}\tau(m)^C/m\ll_C(1+\log x)^{O_C(1)}                \tag{6}
\]
by the Euler product at \(1+1/(1+\log x)\).
The bound \(\tau(m)\ll_\epsilon m^\epsilon\) is used only
with fixed power margins.

For (7) assume \(P\ge A\); if \(P<A\), then
\(|S|\preceq X\ll N^{2/3}\) suffices throughout.
Allow a bound \(|u_a|\le D L^{C_1}\tau(a)^{C_1}\)
with \(0<D\le1\) and any fixed \(C_1\). For \(1\le s\le N\)
decompose
\[
 S(r/s+\beta)=M_q(\beta)+E_s(r,\beta),\qquad
                     q=s/(r,s),\quad r\bmod s .
\]
All numerators are included. There is a choice satisfying,
for \(|\beta|\le1\) and \(0<R_0\le1\),
\[
 \begin{split}
 |M_q(\beta)|&\preceq D\tau(q)^C\,{X\over q(1+X|\beta|)},\\
 \sum_{r\bmod s}|E_s(r,\beta)|^2
      &\preceq D^2 X\big(A+s(1+X|\beta|)\big),\\
 \sum_{r\bmod s}\int_{-R_0}^{R_0}|E_s(r,\beta)|^2d\beta
      &\preceq D^2\big(A+s(1+XR_0)\big).
 \end{split}                                                     \tag{7}
\]
The exponent \(C\) may depend on \(C_1\).
Also \(\int|S|^2\preceq D^2 X\) by Parseval and (6).

We use Note 63, (5): for \(\chi\bmod d,\ d\le N\),
an interval \(I'\) of integers on the \(P\)-dyad and
\(|t|\le(2N)^{30}\),
\[
 \sum_{k\in I'}\Lambda(k)\chi(k)(k/P)^{it}
   ={\bf1}_{\chi=\chi_0}\int_{\widetilde I'}(x/P)^{it}dx
                                         +O(\sqrt P\,L^4).      \tag{8}
\]
The tilde uses outer half-integers. As proved there, [D]
gives an analytic logarithm after removing the principal pole;
Borel–Carathéodory and Cauchy bound the logarithmic derivative
on the shifted line by \(O(L^3)\). Perron at half-integers
gives (8), with no reciprocal bound of size \(N^\epsilon\).

Group by \(g=(a,s)\), \(d=s/g\). Omitting powers of primes
dividing \(d\) costs \(O(L^2)\) per label before its coefficient,
hence \(\preceq DA\) on the wave. Their squared sum over
\(r\) is \(\preceq D^2 s A^2\), absorbed in the pointwise
square bound since \(A^2\le X\), and after multiplication by
\(2R_0\) in the integrated bound. For the units expand
\[
 e(r(a/g)k/d)=\sum_{\chi\bmod d} c_{g,\chi}(r)\chi(a/g)\chi(k),
 \qquad
 c_{g,\chi}(r)={1\over\varphi(d)}
             \sum_{u\bmod d}^{*}e(ru/d)\overline{\chi(u)}.
\]
The transforms for distinct \(g\) have disjoint additive
frequency supports since \(u/d\) is reduced. Therefore
\[
 \sum_{r\bmod s} c_{g,\chi}(r)
     \overline{c_{g',\chi'}(r)}
       = {\bf1}_{g=g'}{\bf1}_{\chi=\chi'}\,{s\over\varphi(d)}.   \tag{9}
\]
This avoids any worst-case divisor count at \(s\).

Represent \(ak\in K\) by a smooth cutoff \(h(\log(ak))\),
convolving at radius \((2N)^{-3}\) with a fixed unit-mass
bump after placing boundaries at logarithms of half-integers.
Its Fourier mass is \(O(L)\) by bounded variation, support
length \(O(L)\) in the log variable and rapid decay past
\((2N)^3\). The resulting twist is \((ak)^{iv}\).
For the remaining phase invert
\[
       G(t,\xi)=\int\psi(w)e(\xi e^w)e^{-itw}\,dw,\qquad
                        \xi=X\beta,
\]
at \(w=\log(ak/X)\). Here \(\psi\) is fixed smooth of
compact support, identically one on \([-\log2,\log4]\).
Both inversions may be truncated at \((2N)^{12}\) with
error \(O(DN^{-50})\) on the wave by repeated integration
by parts. Replace the long twisted sum by (8) at \(t+v\).
Inverting the main term gives per label the integral of
\(h(\log(ax))e(\beta ax)\) on the corresponding real
interval, times \(u_a\) and the principal coefficient.
The bump is one there. This coefficient equals
\[
 c_{g,\chi_0}(r)=\mu(q/(q,a))/\varphi(q/(q,a)),
\]
since \(r/d\) has reduced denominator \(q/(q,a)\).
The integral costs \(O(P/(1+X|\beta|))\) by bounded variation.
Summing absolute coefficients by \((q,a)\) with (6),
submultiplicativity of \(\tau\) and \(d'/\varphi(d')\ll L\)
for \(d'\le N\) proves the first line of (7).
Use the complete integrals to define \(M_q\).

For the errors put \(Z=A/g,\ T=1+Y,\ w(t)=(1+|t|/T)^{-20}\),
with \(Y=X|\beta|\) for pointwise use and \(Y=XR_0\)
for integration. For
\[
 A_\chi(t)=\sum_{\substack{a\text{ in dyad}\\(a,s)=g}}
              u_a\chi(a/g)a^{iv}(a/A)^{it}
\]
one has
\[
 \sum_{\chi\bmod d}\int w(t)|A_\chi(t)|^2dt
      \preceq D^2(Z+dT)Z\tau(g)^{2C_1}.                         \tag{10}
\]
Indeed on \([-T,T]\) use Plancherel with a box of width
\(1/T\), bounding by \(O(T^2)\) times the integrated square
of the subsum in a moving interval of that log width in
\(\log(a/g)\). Orthogonality and Cauchy on residue classes
cost \(O(d+Z/T)\) times the coefficient square sum, and each
term occurs over length \(1/T\). Apply (6), then sum over
dyadic multiples of \(T\). Nonempty groups have \(Z\ge1/2\).

For arbitrary inputs \(B(t)\), both the squared modulus at
\(|\xi|\le Y\) and the integral of that squared modulus over
\(|\xi|\le Y\), for \(\int G(t,\xi)B(t)\,dt\), are
\(\ll\int w(t)|B(t)|^2dt\). On \(|t|\le C'T\) use
Plancherel in \(t\) for \(G\) and Cauchy for the pointwise
bound; for the integral use successive Plancherel in \(\xi\)
and the log coordinate (the substitution \(x=e^w\) has
bounded Jacobians on the fixed support). For \(C'\)
large the remaining range has \(G(t,\xi)\ll|t|^{-20}\)
by nonstationary phase; weighted Cauchy suffices even after
integration over \(2Y\).

Apply this to \(A_\chi\) times the error in (8). Use (9)
before estimating each group and the Fourier mass bound
for the other twist. The pointwise square contribution of
the group after summing numerators is
\[
 \preceq D^2{s\over\varphi(d)}P(Z+dT)Z\tau(g)^{2C_1}
 \preceq D^2 X(A+sT)\,{\tau(g)^{2C_1}\over g}.
\]
In the integrated version divide by \(X\) from the Jacobian.
Sum over \(g\mid s\) using (6). This proves (7).

## 3. Large values at a fixed label scale

We claim for (5)
\[
                  \int_{\mathfrak d}|S|^4
                                 \preceq N^{5/2}A^{-1/2}.       \tag{11}
\]
The right side is at least a constant times \(N^{7/3}\).
For \(P<A\) use the trivial bound and Parseval.

Split the coefficients into \(O(L)\) layers, one of modulus
at most two and the others \(T_0<|u_a|\le2T_0\) for powers
of two \(T_0\ge2\). Use \(T_0=1\) on the first layer.
On any layer we can take \(D=T_0^{-20}\) in (7) and Parseval,
increasing \(C_1\) once for all. Indeed
\(T_0^{20}|u_a|\le |u_a|^{21}\) on higher layers.
We still write \(S\) for the individual layer.

With a sufficiently large fixed exponent \(C\) set
\[
 \mathcal P(\theta)=
   \max_{\substack{q\le N\\r\bmod q\ \mathrm{reduced}}}
          {L^C\tau(q)^C N\over q(1+N\|\theta-r/q\|)}.
\]
By (7) this dominates \(|M_q|\) at the nearest signed
distance to the relevant rational center. On \(\mathfrak d\)
we have \(q(1+N\|\theta-r/q\|)\ge N^{1/3}/10\). Bounding
a maximum by summing fourth powers gives
\[
 \int_{\mathfrak d}\mathcal P^4
    \preceq N^3\sum_{q\le N}{\tau(q)^{4C}\over q^3}
                   \min(1,q^3/N)\preceq N^{7/3}                 \tag{12}
\]
by (6). We need only consider \(|S|>2\mathcal P\).
Values below
\[
                  H_0=N^{3/4} A^{-1/4}T_0^2 L^{C_2}
\]
satisfy (11) by Parseval with \(D=T_0^{-20}\).
Choose \(C_2\) sufficiently large after all the local
and bilinear logarithmic costs below. Put \(Q=\sqrt N\)
in this section. On a dyadic level
\[
 \Theta=\{\theta\in\mathfrak d:H\le |S|<2H,\ |S|>2\mathcal P\},
 \qquad H\ge H_0,\qquad V_0=Q^{3/2}/H ,
\]
use \(d\omega=N\,d\theta,\ R=\omega(\Theta)\).
It suffices to show \(RH^4/Q^2\preceq Q^5/\sqrt A\).
The local pointwise bound (7) at a minimizing denominator,
which is reduced and at most \(O(Q)\), gives
\[
 \lambda(\theta)\succeq H^2/N=Q/V_0^2,\qquad
           V_0\le A^{1/4} T_0^{-2} L^{-C_2}.                    \tag{13}
\]
Here \(H^2\) dominates the logarithmic multiple of \(XA\)
since \(A^{3/2}\ll Q,\ X\le2Q^2\).

For \(U\preceq Q^{1/3}\) and \(1\le z\ll QU\), use
\[
 \begin{split}
 \omega\{\phi\in\Theta:\|z\phi\|\ll U/Q\}
              &\preceq T_0^{-40}V_0^2 U,\\
 \#\{1\le z\ll QU:\|z\theta\|\ll U/Q\}
              &\preceq U^2+V_0^2 U\qquad(\theta\in\Theta).
 \end{split}                                                     \tag{14}
\]
For the first, if nonempty, (13) implies
\(QU\succeq Q/V_0^2\succeq A\). Apply (7) with \(s=z\)
and \(R_0=C'U/(Qz)\) around all numerators. The main term
is below half the wave, and \(A+z(1+XR_0)\preceq QU\).
Multiply by \(N/H^2\). For the second, count points of
the determinant-one lattice \((z/Q,Q(z\theta-m))\),
\(z,m\in\mathbb Z\), in a centered box of radius \(O(U)\).
In full rank use volume. On a line the generator length
is \(\succeq V_0^{-2}\) by (13) if its first coordinate
is nonzero, and vertical lines supply no positive \(z\).
In fixed dimension a full-rank box count costs
\(O(\mathrm{volume}/\mathrm{covolume})\): use independent
vectors in the box to tile each coset of their sublattice
by parallelepipeds contained, at the counted points, in
a fixed dilate of the box.

Pair the wave against \(\overline S/|S|\) on \(\Theta\)
using \(d\omega\). Separate \(ak\in K\) as in Section 2.
The Fourier mass costs \(O(L)\); for one frequency the
separated pairing has modulus \(\succeq RH\). Cauchy in \(k\)
and Poisson summation give
\[
 R^2H^2\preceq T_0^2P^2
     \int_{\Theta^2}\#\{a,b\asymp A:\|a\theta-b\phi\|\le C'/P\}
                              d\omega(\theta)d\omega(\phi).     \tag{15}
\]
Indeed the long coefficients have square sum \(O(PL^2)\).
In the other factor majorize the \(k\)-dyad by
\(\Phi(k/P)\), a nonnegative Schwartz function with compact
Fourier support, e.g. a constant times the squared modulus
of a suitable bandlimited bump. The kernel costs \(O(P)\)
times the stated indicator. This uses the actual cap \(2T_0\).

As in [Z], Lemma 3.2, use the unimodular lattice
\((a,b,a\theta-b\phi-m)\) with integer parameters and
a centered box of radii \(C''A,C''A,C''/P\).
Classify contributing pairs by rank of the points and a
dyadic count \(K_0\) of all points in the box. On one
class of product measure \(R_2\),
\[
 R^2H^2\preceq T_0^2P^2K_0R_2,\qquad
      K_0\ge1,\qquad K_0\succeq H^2/(P^2T_0^2).                 \tag{16}
\]
There are \(O(L)\) classes. Rank three gives \(K_0\ll A^2/P\)
by volume, excluded since \(H_0^2\) dominates the required
logarithmic multiple of \(T_0^2 A^2P\). The costs in
(7), (15), (16) are fixed independently of \(C_2\).

In rank one scale by \(\operatorname{diag}(1/A,1/A,P)\).
A primitive line vector has length \(O(1/K_0)\).
The perpendicular sublattice of the dual has planar covolume
\(O(A^2/(PK_0))\), by extending the primitive vector to a
basis and taking the two other dual basis vectors. The planar
area principle gives a nonzero vector
\[
                (A(j-z\theta),A(l+z\phi),z/P)
\]
of length \(O(A/\sqrt{P K_0})\), with \(j,l,z\) integers.
Since \(P\ge A\) tends to infinity, \(z\ne0\).
Choose its sign positive. We have
\[
 \begin{split}
 z&\ll QU,\quad \|z\theta\|,\|z\phi\|\ll U/Q,\\
 U&={Q\over\sqrt{P K_0}}
   \preceq Q\min(P^{-1/2},\sqrt P\,T_0/H)
   \preceq Q^{1/4} A^{1/8}\ll Q^{1/3}.
 \end{split}                                                     \tag{17}
\]
The penultimate bound uses the geometric mean of the two terms
and \(H\ge H_0\).

In rank two the cross product of a basis of the saturated
plane lattice before scaling belongs to the dual, so has
the form \((j-z\theta,l+z\phi,z)\). Each nonzero component
is in modulus the covolume after projection away from that
coordinate. The projection is injective on the plane, so
the rank-two volume estimate gives
\[
 |z|\ll A^2/K_0,\qquad |j-z\theta|,|l+z\phi|\ll A/(PK_0).
\]
Take \(U=QA/(PK_0)\preceq T_0^2V_0^2\preceq Q^{1/3}\)
by (16) and \(X\ll Q^2\). Again \(z\ne0\) since \(U/Q=o(1)\),
and with a positive sign the first line of (17) holds.

Fixing \(\theta\), then counting \(z,\phi\) in (14) bounds
\(R_2\). Substituting in (16) gives
\[
 {RH^4\over Q^2}
    \preceq T_0^{-38}QP^2K_0(U^3+V_0^2U^2).                   \tag{18}
\]
In rank one the expression after \(T_0^{-38}\) is
\[
       \ll Q^4\sqrt P/\sqrt{K_0}+Q^3 P V_0^2
                        \ll Q^5/\sqrt A.
\]
In rank two it is \(Q^2 X(U^2+V_0^2U)
 \preceq Q^4 T_0^4 V_0^4\ll Q^4 A\ll Q^5/\sqrt A\).
Sum the levels, then the layers by the norm triangle
inequality, proving (11).

## 4. Uniform estimates near the moving cut

We need two more polynomial types, always allowing a further
interval restriction \(m\in K\subset[1,2N]\) on the
positive frequencies:
\[
 \sum_{\substack{f\ll N^{127/256}\\m=fj\in K}}
              \xi_f b(j)e(m\theta),\quad b(j)=1\ \text{or}\ \log j;
 \qquad \sum_{m\ll N^{127/256},\ m\in K}\xi_m e(m\theta),
                                                                    \tag{19}
\]
where \(|\xi_l|\le L^C\tau(l)^C\). For these and (5)
each frequency coefficient is bounded by \(L^C\tau(m)^C\)
on increasing \(C\). For all three types, denoting any of
them by \(S\), we have
\[
 \int |S|^2\preceq N,\qquad
 \int_{\mathfrak d}|S|^4\preceq N^{5/2}A^{-1/2},                 \tag{20}
\]
where for (19) the last right side can be replaced by
\(N^{7/3}\), regardless of \(A\) in the allowed range.
For the second type in (19) this is immediate. For the
first take a reduced approximant \(r/q\) with
\(\theta=r/q+\beta,\ q\ll\sqrt N,\ q|\beta|\ll N^{-1/2}\)
by Dirichlet's principle. For \(q\nmid f\),
\(\|f\theta\|\ge\|fr/q\|/2\) since \(fq|\beta|=o(1)\).
The geometric sum and partial summation bound these terms
together by
\[
       O_\epsilon\big((N^{127/256}+q)N^\epsilon\big)\ll N^{2/3}
\]
for small fixed \(\epsilon\), summing reciprocals in
blocks modulo \(q\). For \(q\mid f\) the inner sum costs
\(O(LN/(f(1+N|\beta|)))\); summing by (6) gives
\(O(\mathcal P(\theta))\) on increasing its fixed constants.
Hence (12) proves (20).

For any reduced \(r/q\) with \(q\ll N^{1/3}\) and
\(\theta=r/q+\beta,\ q|\beta|\ll N^{-2/3}L^2\),
\[
 |S(\theta)|\preceq \tau(q)^C
       \left({N\over q(1+N|\beta|)}+N^{2/3}\right).             \tag{21}
\]
For (5) use (7) and \(X\le2N\) or the trivial small case.
For (19) use the preceding argument at this approximant.
Thus all endpoint samples \(\theta=r/q\pm\gamma_{n'}/q\),
\(N\le n'\le2N\), cost \(\preceq\tau(q)^C N^{2/3}\),
even for \(q>Q_{n'}\). Bounds uniform in \(K\) extend
to a further multiplier with bounded supremum and total
variation in \(m\) by partial summation and Minkowski.

For a single upper tail we need a local integral.
Suppose \(\theta\notin\mathfrak d\) and take a minimizing
reduced \(r/q\), so \(q<N^{1/3}/10\) and
\(\|\theta-r/q\|<N^{-2/3}/(10q)\). For \(1/N\le R_0\le1/2\),
\[
 \int_{\substack{v\in\mathfrak d\\\|v-\theta\|\le R_0}}
                   |S(v)|^2dv\preceq R_0 N^{4/3}\tau(q)^C.      \tag{22}
\]
For (5) use (7) at \(r/q\). On \(\mathfrak d\) the main
term has size \(\preceq\tau(q)^C N^{2/3}\), and the error
has squared integral
\[
 \preceq A+q(1+X(R_0+N^{-2/3}/q))
                 \ll N^{1/3}+qNR_0\ll R_0 N^{4/3}.
\]
For (19) it remains to bound \(\mathcal P^2\) in (22).
Its rational \(r/q\) has the required bound on \(\mathfrak d\).
Denominators \(s>N^{1/3+1/24}\) cost \(O(N^{2/3})\)
pointwise before squaring by the fixed power margin.
For other centers \(t/s\ne r/q\), if
\(\|v-t/s\|\ge1/(2qs)\) their maximum before squaring
is \(O_\epsilon(qN^\epsilon)\ll N^{2/3}\). Otherwise
spacing implies \(R_0\gg1/(qs)\) and
\(\|t/s-r/q\|\ll R_0\); the displacement of \(\theta\)
from \(r/q\) is \(o(1/(qs))\). In a dyad \(s\asymp D_0\)
there are \(O(1+R_0D_0^2)\) such centers. At each the
square integrated on \(\mathfrak d\) is at most
\(O_\epsilon(N^{2/3+\epsilon}/D_0)\) by the same tail
integral as (12). In a nonempty dyad the total is
\(O_\epsilon(R_0N^{2/3+\epsilon}(q+D_0))\ll R_0 N^{4/3}\).
This proves (22).

## 5. The coefficient with both physical prefixes

Let \(S,S'\) be two such polynomials for label scales
\(A,B_1\) respectively. We prove
\[
 \sum_{N\le n\le2N}
       \left|\int J_n S_{\le n} S'_{\le n}e(-n\theta)d\theta\right|^2
               \preceq {N^{5/2}\over(AB_1)^{1/4}}.              \tag{23}
\]
The subscripts retain physical frequencies at most \(n\).
We give the endpoint transfer to preserve logarithmic precision.

Up to null sets \(J_n\) is a sum of \(O(L^2)\) levels, each
selecting one indicator from a fixed disjoint family supported
in \(\mathfrak d\). Indeed the original complements are in
\(\mathfrak d\), by reducing any fraction witnessing a
smaller height. Draw all arcs through \(Q_{2N}\) with
parameter \(\gamma_+=\max\gamma_n\), disjoint by spacing
since \(2Q_{2N}\gamma_+=o(1)\). Use their complement
and add back the parts with \(q>Q_n\), then those with
\(q\le Q_n\) and \(q\|\theta-r/q\|>\gamma_n\).
Take dyadic index intervals on the ordered denominator list
and on the strips cut by the finitely many radial parameters.
Each prefix or suffix needs at most one block per length;
take products of two lengths as needed. Discard unused masks.

Expand each prefix as the full wave minus the upper tail.
For the full term, with \(J_i^*\) the disjoint indicators
at one level, Bessel bounds the sum of squares by
\(\sum_i\int J_i^*|SS'|^2\), sufficient by (20) and Cauchy.
For a single tail on \(S\), the coefficient at \(n\) equals
that of \(S\,P_-(J_i^* S')\) since the complementary mode
must be negative. Here \(P_-\) keeps frequencies
\(-2N,\ldots,-1\). Bessel bounds the sum at that level by
\[
                     \int |S|^2\sum_i|P_-(J_i^*S')|^2.          \tag{24}
\]
On \(\mathfrak d\) use (20), Cauchy and
\[
 \left\|\left(\sum_i|P_-(J_i^*S')|^2\right)^{1/2}\right\|_4
       \ll L\|{\bf1}_{\mathfrak d} S'\|_4
\]
by Minkowski, disjointness and the \(L^1\) projection-kernel
bound. Off \(\mathfrak d\), take \(r/q\) as in (22).
The sum of the moduli of the projections is
\(\preceq N^{2/3}\tau(q)^C\). Indeed split the convolution
at \(1/N\) and into dyadic annuli, using the kernel bound
\(O(\min(N,1/\|v-\theta\|))\), disjointness and Cauchy
with (22) for the containing ball. Also
\[
            \int_{\mathbb T\setminus\mathfrak d}
                   \tau(q)^C|S(\theta)|^2d\theta\preceq N .
\]
For this apply (21), summing over reduced \(r/q\) with
\(q\le N^{1/3}\) on intervals of radius \(N^{-2/3}/(10q)\).
The two resulting sums are bounded up to logarithms by
\(N\sum_{q\le N^{1/3}}\tau(q)^{C'}/q\) and
\(N^{2/3}\sum_{q\le N^{1/3}}\tau(q)^{C'}\). Hence the outer
part of (24) costs \(\preceq N^{7/3}\); interchange the
sides for the other single tail.

For the double tail \(m,m'>n\) the offset \(h_0=m+m'-n\)
is at least \(N\); the whole circle gives zero. Use the two
endpoints of each deleted arc, with terms
\(\pm e(h_0(r/q\pm\gamma_n/q))/(2\pi i h_0)\) and the
appropriate signs. Take a common dyadic grid through \(2N\)
starting at zero. In the smallest dyadic interval containing
\(n,m\) they are respectively in the left and right children
of length \(R_1\); similarly use \(R_2\) for \(m'\).
Fix the lengths and assume \(R_1\le R_2\) by symmetry.
The right children \(I,I'\) are fixed on disjoint blocks of
\(n\) of length \(R_1\), clipped to \([N,2N]\), by nesting.
The lengths cost only logarithms.

For \(q\) in a dyad \(D_0\le q<2D_0,\ q\le Q_{2N}\),
subdivide the blocks to lengths at most
\[
                     Z=\min(R_1,\lceil N^{2/3}D_0\rceil).
\]
There are \(O(N/Z)\) such blocks, cutting also when the
base-two floor in \(\gamma_n\) changes. Across one block
\(\gamma_n\) varies by
\(O(L^2(N^{-2/3}Z/N+1/N))\ll L^2 D_0/N\), including rounding
of \(Q_n\). Split further into \(O(L^2)\) subsets with
\(|\gamma_n-\gamma_*|\le D_0/N\), choosing a representative
parameter from each subset. Let \(b\) be the largest target
of the subset. Then \(m,m'>b\) and
\[
 {1\over h_0}={1\over N}\int_0^\infty
           e^{-t(m-b)/N}e^{-t(m'-b)/N}e^{-t(2b-n)/N}\,dt.
\]
The last factor is bounded by \(\exp(-t)\).
Expand the residual exponential at
\(\theta_{rq}=r/q\pm\gamma_*/q\) into three exponential
series for \(m,m',-n\), using the factors
\(m/(2N),m'/(2N),n/(2N),N(\gamma_n-\gamma_*)/D_0,D_0/q\).
The absolute coefficient sum is at most \(\exp(12\pi)\).
The multipliers in \(m,m'\), including the Laplace factors,
are bounded by one with variation at most two.

Minkowski and the dual additive large sieve bound the sum
of squares per subset, up to logarithms, by the supremum
over these multipliers of
\[
                 {Z+D_0^2\over N^2}
           \sum_{q,r}^{*}|S_I^*(\theta_{rq})S_{I'}^{\prime *}
                                            (\theta_{rq})|^2 .  \tag{25}
\]
The stars on waves denote the interval and multiplier; the
sum uses the full clipped dyad. For fixed sign the points
have spacing \(\gg D_0^{-2}\). For the moving \(q\le Q_n\)
decompose that prefix into dyadic blocks, use Cauchy, and
apply the dual large sieve on the containing target interval
of length \(\le Z\) for each block. At fixed length the
denominator blocks are disjoint. This costs only logarithms.

If \(Z\ge D_0^2\), (21) and (6) bound the sum on the right
by \(\preceq D_0^2N^{8/3}\). Over \(O(L^2N/Z)\) subsets
the result is \(\preceq D_0^2 N^{5/3}\preceq N^{7/3}\).
If \(Z<D_0^2\), then \(Z=R_1\). Bound the shorter wave in
square by \(R_1\sum_{m\in I,\ m\le2N}L^C\tau(m)^C\)
and use (21) on the other. For fixed lengths the shorter
right intervals from distinct original blocks are disjoint,
each repeated \(O(L^2)\) times after splitting. Thus (25)
costs in total at most a logarithmic multiple of
\[
             {D_0^4\over N^2}\,R_1 N\,N^{4/3}\ll N^{7/3}
\]
since \(R_1<D_0^2\ll N^{2/3}\). All such costs fit (23)
because \(AB_1\ll N^{2/3}\). This proves (23).

## 6. Disjoint boxes and recovery of the original terms

Fix dyads \(A,B_1\) in the label range. For \(t=0\) first
replace the box indicator by \(\exp(iu\cdot(x+y))\) for any
**common** \(u\in\mathbb R^h\). The summed square over \(n\)
obeys (23). Indeed absorb the separate twists into the record
coefficients. A comparison between polynomial-sized lists
is a sum of \(O(L)\) averages of products of separate
unit-bounded multipliers. Rank the lists together with ties
ordered for the test, and condition on the first differing
binary digit. Equality of preceding prefixes is the expected
product of independent fair signs indexed by the prefixes,
using one common sign list. Apply this to the two record
endpoints and to the label bounds, one key depending on \(n\),
the other on the local record or label. At each fixed choice
the target multiplier has modulus at most one; the remaining
coefficients after summing records are divisor bounded as in
(5). All these reductions cost only logarithms by Minkowski.

For the long weights keep positive frequencies up to \(2N\)
and the physical prefix in (23). Impose \(k>U_n\) by
subtracting a short correction on
\(ak\le Q_{2N}U_{2N}\ll N^{127/256}\) via a comparison.
For the moving bilateral weight use Note 63, (15):
\[
 R_n(a,\cdot)=\Lambda-\Lambda_{\le d_{n,a}}
       -\mu_{\le d_{n,a}}*\log
       +\mu_{\le d_{n,a}}*\Lambda_{\le d_{n,a}}*{\bf1}.          \tag{26}
\]
Here \(\log\) is the arithmetic function \(j\mapsto\log j\).
For the last two terms omit the lower cutoff first and
correct on \(k\le U_n\). The tests \(i\le d_{n,a}\) and
\(j\le d_{n,a}\) are exactly \(ai^2\le P_n,\ aj^2\le P_n\).
Use independent comparison multipliers for these and the
lower cut on each correction. Before separation impose
\(f\le P_{2N}\) for the free progressions with modulus
\(f=ai\) or \(f=aij\), automatic on the true support.
The single truncated \(\Lambda\) term also has
\(ak\le P_{2N}\); impose this before separation.
The free progressions and all short corrections are thus
of types (19): each modulus or physical frequency has
divisor-boundedly many factorizations. The remaining
\(\Lambda\) terms are (5) summed over \(O(L)\) long dyads.
This proves the common-twist estimate including mixed choices.

For the transfer to disjoint boxes use the mixed difference
argument of Note 37. For fixed families at each target
take dual coefficients \(c_{n,B}\) with **one global normalization**
across all targets and boxes:
\[
            \sum_{n=N}^{2N}\sum_{B\in\mathcal B_n}|c_{n,B}|^2=1 .
\]
Replace each point in each sorted coordinate list by its
half-open nearest cell, using adjacent midpoints and outer
gaps of one. Replace a box by the product \(B^*\) of the
corresponding intervals of cells, discarding empty sets.
The new boxes remain disjoint for fixed \(n\): intersecting
ones would share a full grid point. List points have
distance at least \(N^{-C_0}/2\) from every face in their
coordinate.

Set \(f_n(x)=\sum_B c_{n,B}{\bf1}_{B^*}(x)\) on \(\mathbb R^h\).
For a set \(J\) of coordinates take a product \(\Delta_J\)
of first differences by amounts \(r_j>0\) there. Then
\[
             \sum_n\|\Delta_J f_n\|_2^2
                         \ll L^{h-|J|}\prod_{j\in J}r_j.
\]
Indeed at a point at most \(2^{|J|}\) boxes have a nonzero
difference, by disjointness at each translated point.
Use Cauchy and the product bound for one box (length \(O(L)\)
in undifferenced coordinates and symmetric difference length
at most \(2r_j\) in each other one).
Split each Fourier variable into \(|u_j|\le1\) and dyads
\(H_j\le|u_j|\le2H_j,\ H_j\ge1\). On a product cell with
high set \(J\), take \(r_j=1/H_j\); the corresponding
difference multipliers for angular frequency are bounded
below in modulus. Plancherel and Cauchy give
\[
   \int_{\rm cell}\left(\sum_n|\widehat f_n(u)|^2\right)^{1/2}du
                       \ll L^{(h-|J|)/2}.
\]
Convolve in each coordinate with a smooth unit-mass bump
of radius \(N^{-C_0-2}\). This leaves the relevant values
unchanged. Summing the cell estimates now costs only a power
of \(L\), by rapid Fourier decay past \(N^{C_0+2}\) in
each coordinate. Fourier inversion and Cauchy in \(n\) now
bound the globally paired sum for this dyad pair by
\[
 \left|\sum_{n=N}^{2N}\sum_{B\in\mathcal B_n}
                  c_{n,B}Y^{A,B_1}_{n,0}(B)\right|
                   \preceq N^{5/4}(AB_1)^{-1/8}.
\]
The superscript denotes restriction of (2) to that dyad pair.
Taking the supremum over the globally normalized coefficients
and squaring gives (23) up to logarithms for these disjoint
families, with no loss in their size.

For \(t=1/8\) extract \((AB_1)^{1/8}\), absorbing the
remaining bounded factors into the lists. For either \(t\)
each nonempty contribution from this dyad pair has
\(m_n(B)\le4AB_1\), so the weighted squared estimate is
\(\preceq N^{5/2}\) per pair. Use Minkowski over the
\(O(L^2)\) pairs in the weighted square norm.
This proves (3) and hence (4).

## 7. Provenance and limits

* [D] OpenAI, *The extended Riemann hypothesis for Dedekind
  zeta functions*, family 384, commit
  0a7d702ba75db81ba09de7600adeefcd637588c1.
  We use the primitive Dirichlet critical-line theorem
  in the namespace OAI.NumberTheory.GRH, named
  generalized_riemann_hypothesis, including conductor one.
  See Note 63, Sections 2 and 7, for the input and Andrew
  Sutherland's independent check. We did not rebuild this
  external result. Our application is a paper proof, not
  a part of that formalization.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang,
  *A mean-square estimate for the binary Goldbach problem
  under Dirichlet GRH*, Hexagon 2612.01454v1 (2026),
  especially Section 2 and Lemma 3.2. Their classical
  fourth-moment method gives the lattice step here.
  In particular the first term of their (3.7) already
  displays a short-factor scale gain. We do not claim a
  new lattice exponent or improve their ordinary Goldbach
  exponent.
* Earlier project drafts: Note 24r1, Sections 6–7 on moving
  masks and upper tails; Note 30, Sections 3–5 adapting [Z]
  to the B22 mean square with an arbitrary small power loss;
  Note 37, Sections 2–3 on the disjoint-box multiplier;
  Note 63, (5)–(11) on the long character estimate and the
  one-sided method. The present calculation gives a
  logarithmic budget at the label-dependent scale, down to
  the endpoint \(N^{7/3}\) for top labels, with arbitrary
  divisor-bounded short records. The external task
  references are the bilateral split (upstream PR 9933)
  and the separated mean square (PR 9996).

The gain in (4) is smaller than a fixed power of \(N\).
It concerns the original signed coefficients, not their
absolute-value majorants or a count of integers without
prime representations. No estimate \(o(n)\) at every
target follows from it.

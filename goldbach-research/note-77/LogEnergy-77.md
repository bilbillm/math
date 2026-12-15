# The logarithmic energy of the bilateral Vaughan Fourier peaks

**Research note 77.** 15 December 2026 UTC. AI-assisted paper draft.

Above any fixed power threshold strictly between
the comparison error and the peak exponent, the
Fourier energy of the complete separated bilateral
Vaughan residual has order
\(N^{7/3}(\log N)^{28+o(1)}\). The logarithm is
absent for the two von Mangoldt weights. The
mechanism here involves a signed three-choice local
factor. Its maximal fourfold resonance gives 33;
five independent restrictions cost five powers.
For the lower bound we use an averaged positive test
on the denominators, and the **subtraction** of the
near-diagonal strip in the original separation gate.
We use the external primitive Dirichlet critical-line
theorem [D].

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

**Theorem.** Use [D]. For each fixed \(0<\eta<35/1536\),
\(c>0\) and fixed complex \(a_1\ne0,a_2,a_3\), set
\(Z=a_1V+a_2S+a_3M\). Then
\[
 N^{7/3}L^{28}\ \preccurlyeq\
       \int_{|\widehat Z|>cN^{3/2+\eta}}
                         |\widehat Z(\xi)|^2\,d\xi
                      \ \preccurlyeq\ N^{7/3}L^{28}.              \tag{2}
\]
Consequently the **full** sum of \(|Z(n)|^2\) over
the even targets is \(\succcurlyeq N^{7/3}L^{28}\).
We do not claim this logarithmic upper bound for
that full sum. For \(V\) alone even its power is
not determined here.

It suffices to prove (2) for \(V\). In fact [P], (2),
gives \(O(N^{7/3})\) for the corresponding integral
for \(S\); [C], (2), gives a strictly smaller power
for \(M\). Fixed factors in the heights are harmless,
using a slightly smaller positive \(\eta\).
For the upper bound split according to a largest
summand. For the lower bound take the set where
\(|a_1\widehat V|>2cN^{3/2+\eta}\), discarding the
part where one other summand has size at least a
quarter of this Vaughan term. On the discarded
part the Vaughan energy is \(O(N^{7/3})\).
The last assertion on the full sum uses Parseval.

## 2. A model valid for every packet

Write
\[
 \begin{split}
 u&=1/16,\qquad d=125/1536,\qquad U=n^u,\qquad
 D_0=\sqrt{F_n/n^{1/3}}\asymp N^d,\\
 x&=\log(D(a)/D_0),\qquad Y=(\log n)/24,\qquad
 D=D_0\exp x,\qquad a=F_n/D^2 .
 \end{split}
\]
The log coordinate runs from \(0\) to \(Y\). Use angular
frequencies on the line, with transform
\(\int f(x)\exp(-itx)\,dx\); on the circle keep
the convention of (1).

Let \(Q=N^{1/6}\). At each of \(\xi,\xi+1/2\)
take the unique reduced \(t/q\) with \(q\le Q\)
at circle distance \(|\delta|\le1/(qN^{5/6})\),
if there is one; \(\delta\) is frequency minus center.
For this center put
\[
       \mathcal H=\sum_{n=N}^{2N} e(n\delta)H_{q,n}
\]
with the sum over **all** integers and \(H_{q,n}\)
as in [F], (5), for \(11,w_n^*\). Use zero if
there is no such center. By [F], (4)–(6),
\(\widehat V\) is the half-sum of these two packets
up to \(O_\epsilon(N^{3/2+\epsilon})\) uniformly.

To describe their coefficients let
\[
 \begin{split}
 M_b(v)&=\sum_{\substack{j\le\exp v\\(j,b)=1}}\mu(j)/j,
         & T_b(v)&=\int_v^\infty M_b(w)\,dw,\\
 \beta(k)&=\mu(k)\varphi(k)/k,
         & A'_v(D)&=\sum_{k\mid v}\beta(k) M_k(\log(D/k)).
 \end{split}
\]
The index \(v\) in \(A'_v\) is a positive integer.
The prime is not a derivative. Put
\[
 \begin{split}
 G_v(D,C)&=\sum_{k\mid v}\beta(k)
                  (-C M_k+T_k)(\log(D/k))\\
 &\quad+\sum_{\substack{p^j\le D\\p\mid v,\ j\ge1}}
 {\log p\over p^j}
   \left[(v,p^j)A'_{v/(v,p^j)}(D)-A'_v(D)\right],\\
 A_q(x,C)&=-\sum_{t\mid q}\mu(t) M_q(\log(U/t))G_{q/t}(D,C).
 \end{split}                                                       \tag{3}
\]
Unless indicated otherwise \(p\) is prime. Use
\(\gamma_E\) for Euler's constant and set
\[
 \begin{split}
 C_+&=\log n-\log F_n+\gamma_E,\\
 C_-&=\log(q/\gamma_n)-\log F_n+\gamma_E+O(1),\\
 J_q(n)&=\iint_{\substack{x,y\in[0,Y]\\|x-y|>h_n}}
             A_q(x,C_+)A_q(y,C_-)\,dx\,dy .
 \end{split}
\]
The bounded term in \(C_-\) is fixed by the endpoint
integrals of [V], (7). Uniformly for **all** \(q\le Q\),
\[
      H_{q,n}={4\over\pi^2\gamma_n q}
                  \left(J_q(n)+O(N^{-1/100})\right).              \tag{4}
\]

Here is the verification, including nonsquarefree
denominators. As in [V], (6)–(8), put
\[
 \begin{split}
 Z_q(a,z)&={\mu(q/(q,a))\over a\varphi(q/(q,a))}
       -\sum_{\substack{j\le D\\q\mid aj}}{\mu(j)\over aj}
                                      (z-\log a-\log j)\\
    &\quad+\sum_{\substack{j,s\le D\\q\mid ajs}}
                 {\mu(j)\Lambda(s)\over ajs}.
 \end{split}
\]
By [F], (14)–(17), the coefficient is
\[
 {q\over\pi^2\gamma_n}\sum_{a,b}^*
       \alpha_n(a)\alpha_n(b) Z_q(a,z_+)Z_q(b,z_-)
                         +O_\epsilon(N^{1/3+\epsilon}),
\]
where \(z_\pm=C_\pm+\log F_n-\gamma_E\). Indeed
the endpoint argument of [V], Section 2, uses only
\(\ell=\gamma_n/q\), \(N\ell\gg N^{1/6}\) and the
absolute mass bound \(q\sum_a|\alpha_n(a)Z_q(a,z)|
\lesssim1\) for \(|z|\ll L\), valid throughout this
range. The normalized error fits (4).

Over any interval of \(x\), the sum of
\(q\alpha_n(a)Z_q(a,z)\) equals the integral of
\(2 A_q(x,C)\), \(C=z-\log F_n+\gamma_E\), up to
\(O_\epsilon(N^{-1/48+\epsilon})\). To see this
expand \(\alpha_n\) at \(m\le U\). The mean of the
first numerator divided by its totient on multiples
of \(m\) is \({\bf1}_{q\mid m}\), as in [P], (7):
expand by \(c_q(a)/\varphi(q)\), with \(c_q\) a
Ramanujan sum. Its interval discrepancy on the
multiples is \(O(\tau(q)^2)\), by the expansion
\(c_q(a)=\sum_{j\mid(q,a)}j\mu(q/j)\).
For the remaining terms the density of multiples
of \(m\) with \(q\mid ajs\) is \((q,mjs)/(qm)\),
and similarly without \(s\), with unit discrepancy.
For fixed \(m,j,s\) the cutoffs still give an interval.
Partial summation and harmonic sums thus cost
\(\lesssim q U N^{-1/4}\lesssim N^{-1/48}\).
Write \(m=ti\), \(t=(m,q)\); on nonzero Möbius
terms \((i,q)=1\), and conversely coprime \(i\)
give exactly the required gcd. Using
\(|da|/a=2|dx|\) gives the formula for \(A_q\)
with \(G_v\) initially equal to
\[
 {\bf1}_{v=1}
 -\sum_{j\le D}{\mu(j)(v,j)\over j}(z-\log a-\log j)
 +\sum_{j,s\le D}{\mu(j)\Lambda(s)\over js}(v,js).
\]

For the change to (3) use the following facts.
For \(v\ge0\), \(M_1(v)\ll\exp(-v/4)\) by [D]
at conductor one as in [F], (19)–(21). Both \(M_b\)
and \(T_b\) are obtained from \(M_1,T_1\) respectively
by summing their translates by \(\log j\) with weight
\(1/j\), over \(j\) supported on the primes of \(b\).
In particular
\[
 |M_b(v)|+|T_b(v)|\ll \tau(b)^{C_0}\exp(-\max(v,0)/4),
 \qquad \int_{\mathbb R}M_b=b/\varphi(b),                         \tag{5}
\]
for some absolute \(C_0\), using the Euler product at
\(3/4\) for the bound and the derivative of the
reciprocal zeta function at one for the integral.
The gcd expansion gives \(A'_v=\sum_{j\le D}\mu(j)(v,j)/j\).
Its log-weighted analogue by partial summation is
\[
 (\log D)A'_v-{\bf1}_{v=1}+\sum_{k\mid v}\beta(k)T_k(\log(D/k)),
\]
using \(\sum_{k\mid v}\mu(k)={\bf1}_{v=1}\).
For the double sum use \((v,jp^i)=(v,p^i)(v/(v,p^i),j)\)
and \(\sum_{s\le D}\Lambda(s)/s=\log D-\gamma_E+
O_\epsilon(D^{-1/2+\epsilon})\) by [D] at conductor
one as in [C], (18). This gives (3) up to
\(O_\epsilon(D^{-1/2+\epsilon}|A'_v|)\), since
\(\log a+2\log D=\log F_n\). This error fits the
asserted interval bound by \(d/2>1/48\).
All model functions involved are bounded by
\(L^{O(1)}\tau(q)^{O(1)}\) by (5) and (3).
Apply the interval estimate successively in the
two fibers of the separation gate, each a union of
at most two intervals, using the absolute masses
just given. This proves (4).

## 3. Averaging over all packets before taking absolute values

We prove, uniformly in \(n\),
\[
         \sum_{q\le Q}{1\over q}|J_q(n)/L^2|^2
                                    \preccurlyeq L^{28}.           \tag{6}
\]
This suffices for the upper bound in (2). Indeed
on the indicated high set the packet error can be
absorbed. Bound the square by a constant times
the sum of the two packet squares. Extend each
packet's integral to the whole circle separately,
then apply Parseval, (4) and \(\varphi(q)\le q\),
using \(\gamma_n\asymp N^{-2/3}L^2\).

We first justify smoothing **only** the arithmetic
kernels. This will enable an absolutely convergent
Fourier calculation with no loss of a power of \(L\).
All fixed exponents denoted by \(C_0\) below may be
enlarged, independently of the large smoothing
parameter \(B\). We use
\[
 \sum_{q\le Q}\tau(q)^{C_0}/q\ll L^{O_{C_0}(1)},\qquad
 \sum_{q\le X}\tau(q)^{C_0}\ll X(1+\log X)^{O_{C_0}(1)},
\]
by Euler products and the first estimate with
\(Q\) replaced by \(X\). Put
\(\varepsilon=L^{-B}\). For \(T_1\) first cut off
smoothly below \(-2L\), with zero below \(-3L\)
and a monotone transition. Convolve this kernel
and \(M_1\) with a fixed nonnegative smooth bump
of mass one rescaled to support \([-\varepsilon,\varepsilon]\).
For the coprime versions use the same translation
sums as in (5). The negative cutoff costs at most
\(O(\exp(-L/4)\tau(b)^{C_0})\) at the needed arguments
\(\ge-L\), by summing \(1/j\) for \(j\ge\exp L\)
with the Euler product at \(3/4\) (a bounded shift
is harmless). On intervals within \([-L,L]\)
the variation of the uncut \(M_b,T_b\) is
\(O(L\tau(b)^{C_0})\) by harmonic summation and (5).
Hence the integrated error in the \(x,y\) factors
of (3) costs \(O(\varepsilon L^{C_0}\tau(q)^{C_0})\)
in \(J_q\) apart from exponentially small terms.

There is one point-sampled factor
\(M_q(\log(U/t))\). If \(t\le U L^{-B/4}\), its
error is \(O(L^{-B/4})\) by absolute harmonic
summation over the short interval. Otherwise a
jump requires \(j\le 2L^{B/4}\) and
\(|tj/U-1|\ll\varepsilon\) for some positive integer
\(j\). For each \(j\), the sum of
\(\tau(q)^{C_0}/q\) over affected multiples of these
\(t\) is
\[
 \ll L^{O_{C_0}(1)}
       \sum_{|tj/U-1|\ll\varepsilon}{\tau(t)^{C_0}\over t}
             \ll L^{O_{C_0}(1)}\varepsilon^{1/2}.
\]
The latter inequality follows by Cauchy and the
dyadic divisor bound since \(U/j\gg N^{u/2}\)
for large \(N\). Summing in \(j\) leaves a saving
\(L^{-B/4}\) before fixed losses. Thus the discarded
terms contribute \(o(1)\) in the norm of (6), taking
\(B\) sufficiently large.

For the ordinary angular transform on the line,
\[
 |\widehat M_1(t)|\ll{\log(2+|t|)\over1+|t|},\qquad
       |\widehat T_{1,\mathrm{cut}}(t)|/L\ll {1\over1+|t|}.        \tag{7}
\]
For the first, truncate the positive tail at a large
multiple of \(\log(2+|t|)\) by (5), then use bounded
variation there. For the second use the \(L^1\) norm
and total variation. The bump contributes rapid
decay beyond \(L^B\); thus we may truncate frequencies
at \(L^{B+10}\) at negligible cost, using (7) and the
absolute bound \(\tau(b)^{C_0}\) for coprime factors
\(\prod_{p\mid b}(1-p^{-1-it})^{-1}\). Below these
cutoffs (7) costs at most \(\preccurlyeq (1+|t|)^{-1}\)
for either normalized kernel.

Consider the integral with two factors \(A_q/L\).
By a fixed finite splitting and the triangle
inequality remove the scalars \(C_+/L,C_-/L\),
both bounded. In particular the latter's dependence
on \(q\) need not be multiplicative. Each wave now
uses the frequencies \(\theta_i,\phi_i\) at
\(\log(U/t)\) and \(\log(D/k)\) respectively.
In a squared integral there are four such waves
\(i=1,\ldots,4\), with frequencies reversed on
conjugate factors. Write \(q=h r\), where all prime
exponents in \(h\) are at least two and \(r\) is
squarefree and coprime to \(h\). Fix \(h\).

For clarity, each wave in (3) is built out of
divisor choices \(t\mid q,\ k\mid q/t\) with
coefficient \(\mu(t)\beta(k)\), up to a common
sign and any marked-prime multiplier specified
below. In the absence of a mark at a prime \(p\mid r\)
there are three choices: unused, in \(t\), or in \(k\).
After inversion their local factor, including the
coprimality multipliers from (7), is
\[
 \begin{split}
 F_{p,i}
 &= {1\over1-p^{-1-i'\theta_i}}
       \left(1-p^{-i'\theta_i}
         -{(1-1/p)p^{-i'\phi_i}\over1-p^{-1-i'\phi_i}}\right)\\
 &=1-p^{-i'\theta_i}-p^{-i'\phi_i}+O(1/p).
 \end{split}                                                       \tag{8}
\]
Here \(i'=\sqrt{-1}\), as distinguished from the
wave index. The factors at primes of \(h\), including
all divisor choices, cost at most \(\tau(h)^{C_0}\).
Translations by \(\log U,\log D_0\) have modulus one.

The last sum in \(G_v\) in (3) marks a single prime
\(p\mid q/t\), imposes an interval \(D\ge p^j\)
on that wave, and uses \(M_k\) with multiplier
\[
 {\log p\over Lp^j}(q/t,p^j)
     \quad\text{or}\quad -{\log p\over Lp^j}.
\]
In the first case \(k\) must divide
\((q/t)/(q/t,p^j)\), in the second \(q/t\).
For \(p\mid h\) these rules only change the choices
at \(h\), and the sum of absolute multipliers over
\(j\) is \(O((1+v_p(h))\log p/L)\). For \(p\mid r\)
they leave bounded local factors with \(p\nmid t\),
at total cost \(O(\log p/L)\) over \(j\). These
claims also follow directly from (8) with the
disallowed choices omitted.

For each fixed \(h\) extend the sum of the nonnegative
squares with weight \(1/r\) to **all** subsets of
primes \(p\le Q,\ p\nmid h\), using the just described
smoothed, truncated expressions even beyond the
original range. Expand the square only afterwards.
Everything here is finite or absolutely convergent.
Fix a marking pattern including any coincidences
among at most four marked primes. At each unmarked
prime outside \(h\), summation over presence or
absence gives
\[
          1+{1\over p}\prod_{i=1}^4 F_{p,i}.
\]
Only now take absolute values. The modulus of this
product over primes is at most a constant times
\(\tau(h)^{C_0}\mathcal E(\boldsymbol\xi)\), where
\[
 \begin{split}
 \boldsymbol\xi&=(\theta_i,\phi_i)_{1\le i\le4},\\
 \mathcal E(\boldsymbol\xi)
 &=\exp\left(\sum_{p\le Q}{1\over p}
       \Re\prod_{i=1}^4(1-p^{-i'\theta_i}-p^{-i'\phi_i})\right).
 \end{split}                                                       \tag{9}
\]
Indeed the \(O(1/p)\) errors of (8) now cost
\(O(1/p^2)\), and omission of the primes of \(h\)
and up to four other primes is covered by the stated
factor. Each distinct marked prime outside \(h\)
carries \(1/p\) and at least one \(\log p/L\), at
bounded total cost by Mertens' estimate. We may
sum over the marks using the uniform interval
bound below. Finally
\(\sum_{h\ \mathrm{squarefull}}\tau(h)^{C_0}/h<\infty\)
by the Euler product.

Let \(D_L(t)=\min(L,1/|t|)\), interpreted as \(L\)
at zero, and define
\[
 K_L(v,w)=D_L(v)D_L(w)
        +D_L(v+w)(D_L(v)+D_L(w)).
\]
The Fourier transform of the separated gate over
any subrectangle of \([0,Y]^2\) is bounded by
\(O(K_L(v,w))\). If both frequencies are small
use the area. Otherwise integrate first in a
variable of frequency at least \(1/L\) in absolute
value: on a bounded number of intervals its fiber
endpoints are constant or have slope one. Each
remaining integral has frequency that of the other
variable, or the sum. In particular this estimate
is independent of all mark choices. We have reduced
(6) to
\[
 \int_{\|\boldsymbol\xi\|_\infty\le L^{B+10}}
            \mathcal E\,d\lambda\ \preccurlyeq L^{28},
 \quad d\lambda={K_L(\phi_1,\phi_2)K_L(\phi_3,\phi_4)
                      \,d\boldsymbol\xi
                  \over\prod_i(1+|\theta_i|)(1+|\phi_i|)}.        \tag{10}
\]
The mass of this measure on the indicated box is
\(\preccurlyeq1\), by integration also in the
coordinates \(v,v+w\) or \(w,v+w\).

## 4. Five restrictions at the maximal resonance

For any frequency \(v\) in a fixed power range
\(|v|\le L^{O(1)}\),
\[
    \sum_{p\le Q}{\cos(v\log p)\over p}
       =\int_1^L {\bf1}_{|v|x\le1}{dx\over x}
                            +O(1+\log\log L).                    \tag{11}
\]
Indeed below \(\exp((\log L)^2)\) both measures
have mass \(O(1+\log\log L)\). Above this cutoff use
partial summation and the RH prime number theorem
from [D], with a negligible error even after
differentiating the oscillation. In \(dx/x\) the
cosine can be replaced by the indicated cutoff
at bounded cost by Taylor expansion and integration
by parts; changing \(\log Q\) to \(L\) also costs
a bounded amount.

Expand (9) in the 81 choices of zero, \(\theta_i\)
or \(\phi_i\) in each slot. Each form \(f\) is
their sum and its coefficient is \((-1)^k\) for
\(k\) nonempty choices. The right side of (11)
therefore counts, with signs, the forms of size
at most \(1/x\), including zero. Discard the set
of \(x\in[1,L]\) on which any nonzero value has
absolute value in \([1/(Kx),K/x]\), with \(K\)
a sufficiently large absolute constant. This costs
only \(O(1)\) in logarithmic length. On what remains
the small forms are exactly the forms in their
rational span: any dependence on a basis of small
forms uses bounded coefficients since the list
is fixed, and we take \(K\) large enough for all
such dependences.

Quotient the formal rational space on the eight
coordinates by this span, denoting the images of
the two coordinates in slot \(i\) by \(a_i,b_i\).
The signed count is the constant coefficient
\[
                 [1]\prod_{i=1}^4(1-X^{a_i}-X^{b_i}).             \tag{12}
\]
It can be integrated over a probability torus:
choose a rational basis of the quotient and clear
the finitely many denominators. For any slot with
three distinct exponents its absolute fourth moment
is at most 19. Indeed the additive energy of three
distinct points in a torsion-free group is at most
19: among unordered pair sums only a doubled point
and the sum of the other two can agree, for at most
one midpoint. With a nonzero repeated exponent
\(a_i=b_i\ne0\) the moment is 33; with a zero
coordinate it is one. Thus by Hölder any slot other
than a nonzero repetition makes (12) at most
\(33^{3/4}19^{1/4}<29\), hence at most 28 by
integrality.

For four nonzero repetitions let \(n_k\) count
\(k\)-subsets of the four \(a_i\)'s, with indices,
summing to zero. The answer is
\(1+4n_2-8n_3+16n_4\). If \(n_4=0\) this is at
most 25. If \(n_4=1\) then \(n_3=0\) and opposite
pairs occur in complementary pairs. Two different
partitions into opposite pairs force the four
exponents to consist of two copies of each of
\(a,-a\); then \(n_2=4\) and the answer is 33.
Otherwise it is at most 25.

Let \(R_0=\|\boldsymbol\xi\|_\infty\), and let
\(\Delta\) be the sup-norm distance of \(\boldsymbol\xi\) to
the union of the lines
\[
       \theta_i=\phi_i=\epsilon_i z,\qquad
       \epsilon_i\in\{-1,1\},\quad\sum_i\epsilon_i=0 .
\]
In the exceptional case of 33 the linear equations
defining one of these lines belong to the span of
small forms, so \(\Delta\ll1/x\), again by bounded
linear combinations. Also for \(x<1/(4R_0)\) the
signed count is just one, since all forms are small.
Consequently (11) and (12) give
\[
 \mathcal E\ \preccurlyeq\
 L^{28}\min(1,\max(L^{-1},R_0))^{27}
                 \max(1,\min(L,1/\Delta))^5 .                    \tag{13}
\]

To integrate the last two factors, cover
\(\Delta\le1\) by dyadic neighborhoods of radii
\(L^{-1}\le\delta\le1\), stopping at \(L^{-1}\).
Levels cost only \(O(\log L)\). For \(R_0\le10\delta\)
the suppression of power 27 pays for \(\delta^{-5}\).
Otherwise, dyadically \(R_0\asymp r_0\), all
coordinates are of size \(\asymp r_0\). Given
\(\phi_1\), each of the four \(\theta_i\)'s lies
in an interval of length \(O(\delta)\) about a
prescribed signed copy of \(\phi_1\); this costs
at most \(O((\delta/(1+r_0))^4)\) in \(\lambda\).
The first \(\phi\)-pair costs \(\preccurlyeq1\).
For the second pair, also constrained near signed
copies of \(\phi_1\), the product term of \(K_L\)
costs \(O(\delta^2/r_0^2)\); the sum-frequency terms
cost \(\preccurlyeq\delta/r_0\) by integration in
the sum variable. Thus five powers of \(\delta\)
are gained. The potential \(1/r_0\) loss at zero
is covered by the suppression in (13). Summing
levels proves (10) and hence (6).

## 5. A family for the reverse inequality

Fix
\[
 \begin{split}
  &0<\theta_1^*<\theta_2^*<35/1536-\eta,\qquad
      A=(\log L)^{10},\qquad X={L\over(\log L)^{10}},\\
  &Y_0={L\over(\log L)^7},\qquad T=X/A,\qquad
       \mathcal P=\{p:\exp A<p\le\exp X\}.
 \end{split}
\]
In the rest of the proof \(X\) without indices is
this real parameter. Use \(s\) squarefree supported
on \(\mathcal P\), with \(\omega(s)\le1000\log L\),
including \(s=1\). In particular \(\log s=o(Y_0)\).
Consider odd reduced denominators
\[
 \begin{split}
 P&=B R s,\\
 N^u\exp(-Y_0)&\le B\le N^u\exp(1),\\
 N^{d+\theta_1^*}&\le R\le N^{d+\theta_2^*},
 \end{split}                                                       \tag{14}
\]
where \(B,R\) are primes (the smoothing parameter
is no longer in use). These representations are
unique, \(\varphi(P)\gg P\), and \(2P<Q\) with
a fixed power margin since \(1/6-u-d=35/1536\).
We shall see that the two packets at denominators
\(P,2P\) reinforce rather than remove the lower
bound.

For \(q=\nu P,\ \nu=1,2\), put
\[
 \ell=\log(U/B),\quad r=\log(R/D_0),\quad
 x'=x-r,\quad I=[-r,Y-r].
\]
Both distances of zero to the boundary of \(I\)
are \(\gg L\); the same holds for every \(\log v\)
with \(v\mid s\). Define for \(e=1,2\)
\[
 \begin{split}
 B_e(v)&=M_1(v)-{\bf1}_{e=2}M_2(v-\log2)/2,\qquad
 C_e^*(v)=\int_v^\infty B_e(w)\,dw,\\
 b_e&=\int_{\mathbb R}B_e,\qquad b_1=1,\quad b_2=0 .
 \end{split}
\]
The last identities follow from (5). For fixed \(s,\nu\)
define the real-valued function of two real variables
\[
 \begin{split}
 \mathcal A(C;\ell,x')
  ={}&\sum_{b\mid\nu}\mu(b)
      \sum_{tv\mid s}\mu(tv)M_\nu(\ell-\log b-\log t)\\
 &\ \cdot\left[
    (-C+\log(s/(tv)))B_{\nu/b}(x'-\log v)
       +C^*_{\nu/b}(x'-\log v)
       +{\bf1}_{\nu/b=2}(\log2)M_2(x'-\log v)\right].
 \end{split}                                                       \tag{15}
\]
In particular \(t,v\) here are coprime. Uniformly
in (14), for any fixed \(J>0\),
\[
   A_{\nu P}(x,C)=-\mu(B)\mu(R)\mathcal A(C;\ell,x')
                              +O_J(L^{-J})\quad (|C|\ll L).       \tag{16}
\]

To check this, first consider \(G_{eRr'}(D,C)\)
for \(r'\mid s\). In (3) all \(k\) missing \(R\)
give negligible \(M_k,T_k\) by (5), since
\(D/(2s)\) exceeds a fixed power of \(N\).
For \(k=Rv\) or \(2Rv\), \(v\mid r'\), remove
odd coprimality conditions and replace the factors
\(\varphi(Rv)/(Rv)\) by one. The cost per term
is \(O(L^{O(1)}\exp(-A/2))\) by the translation
formula following (4), also when the argument of
\(T_k\) is negative. The number of divisor choices
is at most a fixed power of \(L\). Thus the first
sum of (3) gives
\[
   \sum_{v\mid r'}\mu(Rv)(-C B_e+C_e^*)(x'-\log v)
\]
to the required accuracy, and \(A'_{eRr'}\) has
the analogous expansion with \(B_e\) alone.
For \(p=R\) the first marked term is negligible
by (5) for \(A'_{er'}\), the second by \(1/R\).
For \(p\mid r'\), all such primes are below \(D\);
the coefficient \(p\sum_{p^j\le D}\log p/p^j\)
is \(\log p+O((\log p)/p)\) and the subtracted
term is negligible. The extra coefficient of
\(B_e(x'-\log v)\) is thus \(\log(r'/v)\) inside
the signed sum. For \(p=2,\ e=2\), the difference
\(2 A'_{Rr'}-A'_{2Rr'}\) gives the kernel \(M_2\)
by \(M_2(w)=M_1(w)+M_2(w-\log2)/2\). Its multiplier
is \(\log2+O(1/D)\).
In \(A_q\) the divisors containing \(R\) have zero
outer \(M_q\), and those missing both \(B,R\)
are negligible by (5). The remaining divisors have
the form \(Bbt,\ b\mid\nu,\ t\mid s\). Replace
\(M_q\) by \(M_\nu\) at the same cost as before.
This proves (16).

We split (15) as
\[
       \mathcal A=-C\,\mathcal B+\mathcal B_{\log}
                                  +\mathcal C+\mathcal D,          \tag{17}
\]
in the order displayed: \(\mathcal B\) uses just
\(B_{\nu/b}\), \(\mathcal B_{\log}\) includes its
multiplier \(\log(s/(tv))\), \(\mathcal C\) uses
\(C^*_{\nu/b}\), and \(\mathcal D\) is the final
term at 2. Subscripts \(\nu,s\) are suppressed.

A first cancellation is important. The integral
of (15) over \(x'\in I\) is bounded by
\[
        O\left(L\sum_{b\mid\nu}
              |M_\nu(\ell-\log b-\log s)|\right)+O_J(L^{-J}).
                                                                    \tag{18}
\]
In fact the \(B_e\) integral gives \(b_e\), and
the \(C_e^*\) integral gives \(b_e(r+\log v)\)
plus a constant depending only on \(e\), to
exponentially small errors. This follows since
\(C_e^*=b_e\) on negative inputs and decays on
positive inputs. The \(M_2\) integral is likewise
constant up to such an error. Now the \(\log v\)
in the first two terms cancels. The sum over
\(v\mid s/t\) vanishes unless \(t=s\), proving
(18). We shall subtract the complementary strip
\(|x'-y'|\le h_n\) from this small full product.

## 6. A positive test that isolates the signed resonance

Choose a fixed small \(z_0>0\) with
\(|\widehat M_1(z)|\ge1/2\) for \(|z|\le3z_0\),
possible by (5). Define
\[
 \begin{split}
 \mathcal Z&=\{z\in[z_0,2z_0]:\sin(h_N z)>1/2\},\\
 W_s(z)&=\prod_{p\mid s}|1-2p^{-i'z}|^2,\qquad
             w_s=\int_{\mathcal Z}W_s(z)\,dz .
 \end{split}                                                       \tag{19}
\]
The set has length \(\gg1\), and for all our \(n\),
\(h_n-h_N=o(1)\). These weights are independent
of \(n,B,R\). One has
\[
           \sum_s w_s/s\ll T^5,\qquad
           \sum_s w_s^2/s\ll T^{33}/X.                            \tag{20}
\]
Here and below sums over \(s\) have the restrictions
preceding (14). To prove this, put
\[
     J(v)=\int_A^X\cos(vt)\,{dt\over t}
             =\log^+\min(T,1/(A|v|))+O(1).
\]
At zero take \(J(0)=\log T\). By the proof of (11),
but now starting at \(\exp A\), the sum on
\(\mathcal P\) with weights \(1/p\) and cosine
at \(v\log p\) is \(J(v)+o(1)\) uniformly for
\(|v|\le L^{O(1)}\). Extend the nonnegative sums
to unrestricted subsets. Since a local factor of
\(W_s\) is \(5-4\cos(z\log p)\), the logarithms of
the first and second Euler products are
\(5\log T+O(1)\) and
\(25\log T+8J(z-z')+O(1)\); the frequency \(z+z'\)
stays away from zero. Integration in the difference
variable gives \(O(T^{25}+T^{33}/X)\), proving (20).

For two frequencies define
\[
 \begin{split}
 P_s(\theta,\phi)&=\prod_{p\mid s}
                     (1-p^{-i'\theta}-p^{-i'\phi}),\\
 D_z(\theta,\phi)&=\sum_s W_s(z)|P_s(\theta,\phi)|^2/s,\qquad
                D_* = T^{33}/X^2 .
 \end{split}
\]
Here \(D_z\) is nonnegative. Uniformly on \(|\theta|,|\phi|\le L^{1000}\)
and \(z\in\mathcal Z\), the logarithm of the full
Euler product for \(D_z\) equals
\[
 \begin{split}
 &15\log T+10[J(\theta-\phi)-J(\theta)-J(\phi)]-12J(z)\\
 &\quad+4\sum_{\pm}\big[J(z\pm\theta)+J(z\pm\phi)
                              -J(z\pm(\theta-\phi))\big]+O(1).
 \end{split}                                                       \tag{21}
\]
This follows by multiplying the local factors,
since \(|1-p^{-i'\theta}-p^{-i'\phi}|^2\) has
constant 3, two cosine terms of coefficient \(-2\)
and one of coefficient 2. The omitted \(s\) with
too many prime factors cost at most
\[
             2^{-1000\log L}\prod_{p\in\mathcal P}(1+162/p)
                         \ll L^{-500}
\]
in the **product**, by the bound 81 on the local
weight.

The consequences of (21) are as follows.

* Within \(1/X\) in both coordinates of either
  \((z,z)\) or \((-z,-z)\), \(D_z\asymp T^{33}\).
* Outside the two boxes of radius \(1/A\) around
  those points it is \(O(T^{29})\). Indeed \(J\)
  is bounded below; a missing coordinate alignment
  loses four powers. Opposite alignments lose
  the ten powers from the difference term.
* Inside either box centered at \((v,v)\) it is
  \[
       \ll {T^{33}\over
           (1+X|\theta-v|)^4(1+X|\phi-v|)^4}.
  \]
  For these last two upper estimates one can
  drop the cutoff on \(\omega(s)\) altogether.

These estimates select the same-sign diagonal
in two frequencies. Put
\[
       m_h(\phi)={2\sin(h_n\phi)\over\phi}
\]
with the continuous convention at zero, and
\[
 K_\nu(\theta,\phi)=\widehat M_\nu(\theta)
              \sum_{b\mid\nu}\mu(b)b^{-i'\theta}
                                   \widehat B_{\nu/b}(\phi).
\]
By (15) the transform of \(\mathcal B\) in
\(\ell,x'\) is \(K_\nu P_s\). Thus
\[
 \begin{split}
 &\sum_s {w_s\over s}\int_{\mathbb R}
    \iint_{|x'-y'|\le h_n}
          \mathcal B(\ell,x')\mathcal B(\ell,y')\,dx'\,dy'\,d\ell\\
 &\quad={1\over(2\pi)^2}
      \int_{\mathcal Z}\iint_{\mathbb R^2}
         m_h(\phi)|K_\nu(\theta,\phi)|^2
                                D_z(\theta,\phi)\,d\theta\,d\phi\,dz.
 \end{split}                                                       \tag{22}
\]
This is Plancherel and the transform of an interval.
For \(\nu=1\) the right side is \(\gg D_*\), and for
\(\nu=2\) it is \(\ge-o(D_*)\). In both cases its
absolute integral is \(O(D_*)\), also with \(m_h\)
replaced by one.

Here are details of the error estimates. The squared
kernels are bounded and integrable, with tails from
(7); the frequencies above \(L^{1000}\) contribute
negligibly even with \(2h_n\) and the crude bound
\(O(T^{81})\) from the Euler product. Outside the
two larger boxes the bound
\(O(h_n T^{29})=o(D_*)\) suffices. In those boxes
\(m_h\) is uniformly bounded since \(z\ge z_0\).
Outside the smaller neighborhoods of radius
\(L^{-1/3}\), the fourth-power decays above give
\(o(D_*)\) by \(X L^{-1/3}\to\infty\). Inside the
smaller neighborhoods the multiplier is positive
and bounded below, by \(h_n L^{-1/3}=o(1)\) and
(19), also at negative frequencies. For \(\nu=1\)
the kernel has modulus bounded below there; the
two \(1/X\) boxes give the stated lower bound.

We record the estimates that justify inserting
all the other terms of (17). For a family of functions
\(F_s(\ell,x')\) write
\[
 \|F\|_m^2=\sum_s{w_s\over s}\int_{\mathbb R}
                 \int_{\mathbb R} m(\phi)
      |\mathcal F_{x'}F_s(\ell,\phi)|^2\,{d\phi\over2\pi}\,d\ell,
\]
where \(\mathcal F_{x'}\) denotes transformation
only in \(x'\). For \(m=1,|m_h|\) we have
\[
 \|\mathcal B\|_m^2+\|\mathcal D\|_m^2+
                   X^{-2}\|\mathcal B_{\log}\|_m^2\ll D_* .       \tag{23}
\]
For \(\mathcal D\) use the same upper estimates
with the kernel at 2. For \(\mathcal B_{\log}\)
the polynomial \(P_s\) in its transform is replaced
by
\[
       \sum_{p\mid s}(\log p)
           \prod_{\substack{p'\mid s\\p'\ne p}}
                       (1-(p')^{-i'\theta}-(p')^{-i'\phi}).
\]
Indeed \(\log(s/(tv))\) marks a prime in neither
\(t\) nor \(v\). Extend the nonnegative sum of
squares to all subsets, then expand the at most two
marks. Distinct marked primes cost at most a constant
times \((\sum_{\mathcal P}(\log p)/p)^2\), coincident
ones at most a constant times \(\sum_{\mathcal P}(\log p)^2/p\);
both are \(O(X^2)\). The unmarked product is bounded
by the full positive product of (21), since each
summed local factor is at least one. This proves
(23), also controlling the far tail with the same
crude product estimate.

For \(\mathcal C\) cut \(C_e^*\) off smoothly below
\(-2L\), as in Section 3, retaining the notation
\(\mathcal C\). This has no effect on \(I\).
Then
\[
             \|\mathcal C\|_1^2\ll L T^{29}+D_*\ll D_* .          \tag{24}
\]
The kernel in the second variable has squared
\(L^2\) norm \(O(L)\) and bounded variation, so its
transform is bounded around the two alignments
away from zero. Use (21) there and the \(T^{29}\)
bound elsewhere as before.

For each of the three kernels in (23), restricting
\(x'\) to \(I\) changes the function in norm
\(\|\cdot\|_1\) by an exponentially small amount:
all translates are a distance \(\gg L\) from the
endpoints, (5) applies, and there are at most
\(L^{O(1)}\) summands per \(s\). The same holds for
restricting \(\ell\) to
\[
         I_n'=[\log(U/N^u)-1,\ \log(U/N^u)+Y_0]                  \tag{25}
\]
with an error smaller than every fixed inverse
power of \(L\), since \(\log(2s)=o(Y_0)\) and the
left endpoint is negative. Both errors are also
negligible for \(m=|m_h|\) by its supremum \(2h_n\).
For (24) restriction to a rectangle simply reduces
the ordinary norm.

## 7. Transfer to the original integral

We claim the following signed inequality, uniformly
for every integer \(n\in[N,2N]\):
\[
        \sum_P {w_s\over P}\big(J_P(n)+J_{2P}(n)/2\big)
                              \le -c_1 L D_*                     \tag{26}
\]
for an absolute-in-\(N\) positive \(c_1\), with
\(P\) as in (14). We give the details because a
pointwise error of relative size \(o(1)\) in an
arithmetic formula need not suffice after a signed
summation.

Fix \(R\). By (16) we can work with the two factors
\(\mathcal A\) of (15); the common sign squares
away. Put
\[
   c_R=\log(UR/\gamma_n)-\log F_n+\gamma_E .
\]
Both \(C_+\) and \(c_R\) are \(\asymp L\) and
positive. We have
\[
        C_- = c_R+\log(\nu s)-\ell+O(1).
\]
First omit the bounded term; its error is estimated
below. In summation with weight \(1/B\) we may
now replace the primes \(B\) by the integral
\[
                   {d\ell\over\log U-\ell}\quad(\ell\in I_n').
                                                                    \tag{27}
\]
Indeed on this interval every shifted \(M_\nu\)
in \(\ell\) has supremum plus total variation
\(O(L)\) by harmonic summation. All expressions
being summed, including products and the integrals
over \(I\), have variation plus supremum bounded
by a fixed power of \(L\), since \(3^{\omega(s)}\)
is at most such a power. The RH prime number theorem
and partial summation give error \(N^{-u/2+o(1)}\)
times these bounds, uniformly in \(s,n,R\).
The sum of \(w_s/s\) in (20) is polynomial in \(L\).
The same argument applies to nonnegative square
norms over \(I\) without the moving coefficient
\(C_-\). Thus the omitted bounded term costs, after
summing with \(w_s/(sB)\), at most
\[
    O\left({h_n\over L}
           \|\mathcal A(C_+)\|_1\|\mathcal B\|_1\right)
              +o(1)=O(h_n D_*)+o(1)
\]
on the near strip, by the \(L^2\) operator norm
\(2h_n\), Cauchy before (27), then (23)–(24).
Here and below estimates with \(O_J(L^{-J})\)
pointwise errors may take \(J\) arbitrarily large.
For the full rectangle (18) applies with or without
this bounded term, using the same cancellation for
\(\mathcal B\) separately.

The full rectangle product after (27), summed with
\(w_s/s\), is \(O(L T^5)+o(1)\) by (18), (20) and
the integrability of \(M_\nu^2\). Consider now the
near strip. For the leading term \(\mathcal B\)
in each factor we may replace the scalar multiplier
\[
       {C_+(c_R+\log(\nu s)-\ell)\over\log U-\ell}
                 ={C_+c_R\over\log U}+O(Y_0)
\]
by its first term at total cost \(O(Y_0D_*)=o(LD_*)\).
Indeed for any bounded scalar depending on \(s,\ell\)
one can bound the weighted absolute integral of
the strip form by its supremum times the two
\(\|\cdot\|_{|m_h|}\) norms, by Plancherel in \(x'\)
first and Cauchy. This also handles any cross
term of \(\mathcal B,\mathcal B_{\log},\mathcal D\)
other than the leading pair at cost
\(O((X+1)D_*)=o(LD_*)\) by (23), including the
scalar denominator of (27). Terms involving
\(\mathcal C\) cost \(O(h_n D_*)=o(LD_*)\) by
the ordinary norm (24) and the operator bound.
These estimates hold on the actual rectangle by
the restrictions following (25).

For the remaining leading pair, remove the
restrictions as justified there and apply (22).
Thus the near-strip contribution is \(\gg L D_*\)
for \(\nu=1\), and \(\ge-o(L D_*)\) for \(\nu=2\).
The full rectangle was negligible. Subtracting
the strip and summing over \(R\) with \(1/R\), of
total mass \(\asymp1\) by the prime number theorem,
proves (26).

Finally for \(|\delta|\le1/(20N)\), average
\(\widehat V(j/P+\delta)\) over reduced numerators
\(j\bmod P\), then sum these averages with weights
\(w_s\). The second center has denominator \(2P\)
and the same displacement, and both centers meet
the precision condition of Section 2. By (4) and
the even projection, the real part of the result is
\[
 {2\over\pi^2}\sum_{n=N}^{2N}{\cos(2\pi n\delta)\over\gamma_n}
          \sum_P {w_s\over P}\big(J_P(n)+J_{2P}(n)/2\big)
                             +o(N^{5/3}D_*/L).                   \tag{28}
\]
Indeed \(\sum_P w_s/P\ll L^{O(1)}\) by (20), and
\[
    \sum_P w_s\le N^{u+d+\theta_2^*+o(1)},\qquad
         3/2+\eta+u+d+\theta_2^*<5/3 .
\]
This covers both errors in Section 2 and even allows
deleting all values with \(|\widehat V|\le c N^{3/2+\eta}\)
on the left of (28). Its absolute value is
\(\gg N^{5/3}D_*/L\) by (26) and the positive
cosines. Cauchy's inequality on these weighted
averages uses the squared weight sum
\[
          \sum_P{w_s^2\over\varphi(P)}
                \ll {Y_0\over L}\,{T^{33}\over X}
\]
by (20), (27) or Mertens' estimate with prime
number theorem error for \(B\), and (14). The
arcs of these displacements are disjoint by
rational spacing. Integrating the squared lower
bound and dividing by the weight sum now gives
\[
 \int_{|\widehat V|>c N^{3/2+\eta}}|\widehat V|^2\,d\xi
       \gg {N^{7/3}T^{33}\over L X^3 Y_0}
                              \succcurlyeq N^{7/3}L^{28}.
\]
This completes (2).

## 8. Inputs and comparisons

* [D] is the external primitive Dirichlet critical-line
  theorem, including conductor one, in OpenAI family
  384, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  This is a cited input, not a local rebuild.
* [F] Note 72, SHA-256
  05427dd1be7090bb0f5b0083afe145f5078476ca35ea07067d95537dc6d289f9,
  gives the single-rational comparison. [P] Note 73,
  SHA-256
  ce97619d38166291356ca28aef0c2a300b0183cf0cbe47230e4439b8092a5258,
  gives the high-set equivalent for \(S\).
* [V] Note 74, SHA-256
  3139944f0bfa006a7e059ed9b6222bea4bce678a5c52b733d6493829e24a5654,
  already gives the lower bound \(N^{7/3}\) for
  the bilateral energy and a matching power with
  \(N^\epsilon\) loss. [C] Note 75, SHA-256
  58dfa30b46302a793dace9e177507738cec4b7bf2b11e42d284dfed8d844559f,
  supplies the mixed high-set bound and the coprime
  identities used here. Note 76r1, SHA-256
  0276f39611c9bf0eed06122e119416f3c08d605eaeca581bcd6ff5df5305cb18,
  treats widths up to \(N^{o(1)}\) for \(V\).
  The present result identifies the logarithmic
  exponent of its high-set quadratic integral.
* For related local-factor methods see A. Granville,
  D. Koukoulopoulos and J. Maynard, arXiv:1606.06781,
  on moments of smoothed and sharp one-divisor Möbius
  sums, and A. Lartaux, arXiv:2102.06252, on a
  two-divisor Hooley function with Dirichlet character
  weights. Here the two prime assignments in (8)
  are both Möbius assignments, on separate coordinates
  of a Fourier packet, with the subtraction of a
  moving strip. For the different ordinary Goldbach
  second-moment problem see T. Zhou, L. Zou, K. Yang,
  X. Miao and T. Yang, Hexagon 2612.01454v1, Theorem 1.1.

The estimates do not prove an upper bound of power
\(7/3\) for the complete bilateral sum of squares,
let alone pointwise cancellation at all even targets.
No leading logarithmic constant is asserted.

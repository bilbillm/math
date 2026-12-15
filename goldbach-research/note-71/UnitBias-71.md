# Opposite signed biases in the unit and nonunit B22 sums

**Research note 71.** 15 December 2026 UTC. AI-assisted paper draft.

For a family of separated short labels we evaluate the
signed first moment in the unit class of the original
bilateral Vaughan integral. Its main term cancels exactly
with that of the other classes on the same lists. Each
part separately forces squared exponent \(7/3\), also
for mixed choices of the two long weights. The
von Mangoldt pair leaves a different, nonzero term
after the classes are recombined. We use the arithmetic
comparisons of Notes 69 and 70 with the external Dirichlet
critical-line theorem [D]. These are restricted sums, not
a lower bound or a pointwise estimate for the unrestricted
B22 problem.

## 1. Statement

Use [V] (Note 70), (1)–(3), and [A] (Note 69), (1)–(9).
Thus \(N\le n\le2N\) are integers,
\(L=1+\log N,\ Y=N^{1/3},\ U_n=\lfloor n^{1/16}\rfloor,\)
\(Q_n=\lfloor n^{1/3}\rfloor\),
\(\gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n\).
Remove the union \(W_n\) of arcs of radius
\(\gamma_n/q\) at reduced \(t/q\), \(q\le Q_n\),
from the unit-mass circle. With \(e(x)=\exp(2\pi i x)\),
let
\[
 \begin{split}
 d_a&=\lfloor\sqrt{U_n\lfloor n^{111/256}\rfloor/a}\rfloor,
       \qquad \alpha_n(a)=-\sum_{d\mid a,\ d\le U_n}\mu(d),\\
 R_a^0&=\Lambda,\qquad
 R_a^1=\mu_{>d_a}*\Lambda_{>d_a}*{\bf1},\\
 T_n^{ij}(a,b)&=\int_{\mathbb T\setminus W_n}e(-n\theta)
     \sum_{U_n<k\le n/a}R_a^i(k)e(ak\theta)
     \sum_{U_n<l\le n/b}R_b^j(l)e(bl\theta)\,d\theta .
 \end{split}                                                       \tag{1}
\]
Use Dirichlet convolution, \(i,j\in\{0,1\}\) and all
offsets, including zero.

Choose any real \(X\) with
\[
              L^{3/50}\le X\le(\log N)/200 .
\]
For \(r=1,2,3,4\) let \(I_r\) consist of primes \(p\) with
\[
    \tfrac16\log N-(r+1)X\le\log p<\tfrac16\log N-rX .
\]
Use the fixed label sets and mass
\[
 \mathcal A=I_3 I_4,\qquad\mathcal B=I_1 I_2,\qquad
   \mathfrak m=\sum_{a\in\mathcal A}{1\over a}
                       \sum_{b\in\mathcal B}{1\over b}
                    \asymp(X/L)^4 .                               \tag{2}
\]
Here a set product consists of all pairwise products.
Put \(\mathcal N=\{N\le n\le2N: 2\mid n\}\). For \(n\in
\mathcal N\) write
\[
    S^{ij}_z(n)=
          \sum_{\substack{a\in\mathcal A,\ b\in\mathcal B\\ z}}
                \alpha_n(a)\alpha_n(b)T_n^{ij}(a,b),
\]
with the following tests:
**all** means no further test, **unit** means \((ab,n)=1\),
and **off** means \((ab,n)>1\). Parentheses denote gcd.
By reflection these are real. As \((a,b)=1\), unit is
exactly the class \(((a,b),(a,n),(b,n))=(1,1,1)\);
off collects precisely the other classes on these lists.

**Theorem 1.** With [D], uniformly for these choices,
\[
 \begin{split}
  \sum_{n\in\mathcal N}S^{ij}_z(n)
       &={c_z^{ij}\over\pi^2}\mathfrak m
               \sum_{n\in\mathcal N}{1\over\gamma_n}
                        +O(N^{5/3}e^{-X}),\\
 \begin{array}{c|rrr}
        c_z^{ij}&00&10\text{ or }01&11\\ \hline
          {\rm unit}&33&21&12\\
          {\rm off}&-30&-21&-12\\
          {\rm all}&3&0&0
 \end{array}&\ .
 \end{split}                                                       \tag{3}
\]
In particular, putting \(D_z^{ij}=S_z^{ij}-S_z^{00}\),
\[
 {N^{7/3}X^8\over L^{12}}\ll\sum_{n\in\mathcal N}|Z(n)|^2
                       \ll_\epsilon N^{7/3+\epsilon}             \tag{4}
\]
for each fixed \(\epsilon>0\) in the following cases:

* \(Z=S_{\rm off}^{ij}\), or \(Z=D_z^{ij}\) for any
  \(z\) and \(ij\ne00\), throughout the range of \(X\);
* \(Z=S_{\rm unit}^{ij}\) or \(Z=S_{\rm all}^{00}\)
  when \(X=o(\log N)\), along any such choice.

Moreover, in each case there are at least \(N^{1-\epsilon}\)
targets of the corresponding sign for all large \(N\), with
\[
           {\rm sgn}(c)\,Z(n)\ge c_0 N^{2/3}X^4/L^6,              \tag{5}
\]
where \(c\) is the respective coefficient or coefficient
difference in (3) and \(c_0>0\) is an absolute constant.
No simultaneity or positive proportion is asserted.

Indeed, distinct prime bands ensure uniqueness of the
factorizations. Partial summation with the prime number
theorem (or (8) below) gives (2). All labels satisfy
\[
 Y e^{-9X}\le a<Y e^{-7X},\qquad
 Y e^{-5X}\le b<Y e^{-3X}.                                        \tag{6}
\]
In particular they lie in \((n^{1/4},Q_n]\) and
\(\log(b/a)> (1+\log n)^{3/50}\) for all large \(N\).
Each of the four prime factors, called atoms below, is
at least \(N^{1/6-1/40}\); this exceeds \(U_n,d_a,d_b\)
since the latter two are at most \(N^{.105}\) for large
\(N\). Thus \(\alpha_n(a)=\alpha_n(b)=-1\).
The labels occupy no marking bands of Note 61 since their
prime factors have logarithms of order \(L\). They pass
the actual clipping tests.

Since \(\gamma_n^{-1}\asymp N^{2/3}/L^2\), (3) gives
the lower bounds in (4) by Cauchy. For the upper bounds
use [T] (Note 66), (2) for off and [V], (4) for the
differences. A fixed record per selected label and one
box suffice. For the last two cases sum [T], (3)
over \(O(L^2)\) dyad pairs, using their scales
\(A,B_1\) with \(AB_1\gg Y^2e^{-14X}\);
then \(N^{5/2}(AB_1)^{-1/4}\le N^{7/3+o(1)}\).
For (5) discard values below its signed threshold
with small \(c_0\), then use Cauchy with (4) and a
smaller \(\epsilon\).

## 2. Arithmetic reduction and the prime term

Write \(\sum_z\) for the sum over the indicated label
pairs. Use \(P,B,M\) of [A], (2), (3), (6), and
\(\Delta^{ij}\) of [V], (3). Thus \(P_n(a,b)\)
counts true primes \(p,l>U_n\) in \(ap+bl=n\)
with weight \(\log p\log l\). By [V], (5), and Cauchy,
\[
 \sum_{n\in\mathcal N}S^{ij}_z(n)
     =\sum_{n\in\mathcal N}\sum_z(P-B-M+\Delta^{ij})_n(a,b)
                           +O_\epsilon(N^{3/2+\epsilon}).         \tag{7}
\]
Here we need the **structured** comparison of [A].
Subdivide each band geometrically into \(O(L)\)
disjoint prime intervals of endpoint ratio at most
\(11/10\); sum (7) over the \(O(L^4)\) choices, absorbing
this cost in \(\epsilon\). In each choice, at a fixed
class require each of the two short left intervals
to be occupied by a prime factor not dividing \(n\),
**or** to contain a prime divisor of the fixed
\((a,n)\), taking this alternative separately for each
interval. Also require \(a\) below the product of their
upper endpoints, using half-open intervals.
No extra factor is possible since \((11/10)^2<2\).
Apply the same test on the right. These are allowed
occupancy functions and label boxes in [A], Section 1,
common across labels of each class on each side; every
tested prime exceeds \(\exp(\sqrt{\log N})\). The
class selection itself costs nothing in the absolute
class norm.

By [D] for conductor one, specifically Note 64r1, (8),
summed on dyads with zero twist and with higher powers
removed,
\[
            \vartheta(x)=\sum_{p\le x}\log p
                 = x+O(\sqrt x\,L^4)\quad(1\le x\le2N),          \tag{8}
\]
where \(p\) runs over primes. Since \((a,b)=1\), [A],
(7), gives \(|J_n^\infty|\ll L/(ab)\) by the usual
totient bound. Thus
\[
 |M_n(a,b)|\ll {L^5\over ab}
           \big(\sqrt{Nb}+b U_n\big)
          \ll {L^5\over ab}N^{2/3} e^{-3X/2}.
\]
Its total is absorbed in the error of (3) since
\(X\ge L^{3/50}\).

Treat **all** and **unit**, taking off by subtraction.
The first moment of \(P\) is the same to required
precision in both cases. Indeed for \(p,l>U_n\)
the sum \(ap+bl\) is automatically even. Enlarge to
all primes, paying
\(O(L^2 U_{2N}(N/a+N/b))\) per pair, since the
possible exceptions have at least one prime at most
\(U_{2N}\). Loss of the unit test is also covered:
if an atom of \(a\) divides \(n\), then it equals
\(l\), and similarly on the other side. By (8) on
the two triangles \(ap+bl\le2N\) and \(ap+bl<N\)
the answer per pair before these losses is
\[
 {1\over ab}\sum_{n\in\mathcal N}2(n-1)
      +O\left(L^5\left({N\over a}\sqrt{N/b}
                    +{N\over b}\sqrt{N/a}\right)\right).          \tag{9}
\]
Indeed use (8) on the inner prime first, then partial
summation on the outer one against the linear length,
using trivial errors for lengths below one. The area
difference is \(3N^2/(2ab)+O(N/(ab))\), equal to the
main term to this precision. Multiplying the errors
by \(ab\) and using (6) shows that their total and
the preceding losses are \(O(N^{5/3}e^{-X})\).

## 3. Averaging the moving arc expressions

For fixed labels, let \(b_q^z\) denote
\[
 b_q^{\rm all}={\bf1}_{q\mid 2},\qquad
 b_q^{\rm unit}={\bf1}_{q\mid 2ab}
         {\varphi(ab)\over ab}\mu(q/(q,2)).
\]
Then on any interval of targets
\[
 \sum_{n\ {\rm even}}
            \big({\bf1}_z c_q(n)-b_q^z\big)=O(q\tau(q)),          \tag{10}
\]
where \(c_q(n)=\sum_{t\bmod q}^* e(-nt/q)\).
For the mean, insert
\(\sum_{d\mid(ab,n)}\mu(d)\) for the unit test:
the mean of \({\bf1}_{2d\mid n}c_q(n)\) over all
integers is \(\varphi(q){\bf1}_{q\mid 2d}/(2d)\).
Summing gives the stated factor relative to even
integers since \(ab\) is odd squarefree. For the
error, expand \(c_q(n)=\sum_{h\mid(q,n)}h\mu(q/h)\)
and count multiples; \(ab\) has just 16 divisors.

We may replace \({\bf1}_z c_q(n)\) by \(b_q^z\)
in \(B\) and \(\Delta^{ij}\) in (7), at total cost
\(O_\epsilon(N^{1+\epsilon})\). Here are the details
for the moving cutoffs. Use the norm of a scalar
sequence in \(n\) equal to its supremum plus its
total variation on \([N,2N]\). This norm is
submultiplicative. Write \(F=U_{2N}\lfloor(2N)^{111/256}
\rfloor\). For \(q\le F\) put, as in [V],
\[
 \begin{split}
  K_{a,q}&={h_q(a)\over a},
        \qquad h_q(a)={\mu(q/(q,a))\over\varphi(q/(q,a))},\\
  F_{a,q}(m)&=-\sum_{\substack{r\le d_a\\q\mid ar}}
            {\mu(r)\over ar}\log{m\over ar}
    +\sum_{\substack{r,s\le d_a\\q\mid ars}}
            {\mu(r)\Lambda(s)\over ars},\\
  D^i_{a,q}(\beta)&=\sum_{m=1}^n
         \big(K_{a,q}+i F_{a,q}(m)\big)e(m\beta).
 \end{split}                                                       \tag{11}
\]
Here \(i\) is the index in (1). The norms of the
coefficients of \(1,\log m\) in \(K_{a,q}+iF_{a,q}(m)\),
summed in \(a\), are \(O_\epsilon(N^\epsilon/q)\).
Indeed, for \(K\) use [A], (16), with \(G=1\) and
sum over dyads, or directly sum \((a,q)/a\) by
divisors of \(q\). For the free sums use the increasing
tests on \(d_a\) and sum \(L\tau(f)^2/f\) over
multiples \(f=ar\) or \(ars\) of \(q\) through \(F\).
The same applies on the right.

For \(B\) we can use the integral of
\(e(-n\beta)D^0_{a,q}D^0_{b,q}\) on the central
interval \(|\beta|\le\gamma_n/q,\ q\le Q_n\),
instead of the continuous kernel in [A], (3).
Indeed before multiplying by \(K_{a,q}K_{b,q}\)
the discrete sum differs from \(\int_0^n e(x\beta)dx\)
by \(O(1)\) from the geometric formulas, and both
have integral of their modulus \(O(L)\) over
\([-1/2,1/2]\). The continuous product with its
phase is exactly the sine square in [A]. Thus the
total change is \(O_\epsilon(N^{1+\epsilon})\),
using \(|c_q(n)|\le(q,n)\) and
\(\sum_{q\le F}(q,n)/q^2\ll\tau(n)\).

After extracting the coefficients in (11), each
kernel to average is a product of two sums
\(D_n^{[l]}(\beta)=\sum_{m=1}^n(\log m)^l e(m\beta)\),
\(l=0,1\), with phase \(e(-n\beta)\), integrated
either on the full period or on the above central
interval. Its norm in \(n\) is \(O(NL^C)\) for
an absolute constant \(C\). On a full period this
follows also by monotonicity of the convolution.
For the central interval the size is \(O(NL^2)\)
by Parseval. At fixed radius the change at one step
is \(O(L^C)\): use
\(|D_n^{[l]}|\ll L\min(N,1/|\beta|)\), each
added term \(O(L)\), and \(|e(-\beta)-1|\ll|\beta|\)
for the phase. On its active range
\(\min\gamma_n\asymp YL^2/N\) and
\({\rm Var}(\gamma_n)\ll YL^2/N\), by monotonicity
of numerator and denominator separately. The changes
of the radii thus cost at most
\[
   O\left({L^2 q\over(\min\gamma_n)^2}
                                  {\rm Var}(\gamma_n)\right)
                      =O(NL^C)
\]
since \(q\le Q_{2N}\). A single switch-on costs at
most the supremum. These bounds include the complementary
integral by subtraction. Hence by partial summation
in (10) the total cost of replacement is
\[
        \ll_\epsilon N^{1+2\epsilon} L^C
                       \sum_{q\le F}{q\tau(q)\over q^2},
\]
which suffices upon reducing \(\epsilon\).

## 4. Cancellation of the area term

Now write \(q=t u,\ t=1,2,\ u\mid ab\) for the
only denominators surviving (10); for all, only
\(u=1\) occurs. Through the cutoff \(Q_n\) we have
precisely \(\omega(u)\le2\), where \(\omega\)
counts distinct prime factors. Indeed two atoms
give at most \(Y e^{-2X}\), while three give at
least \(N^{3(1/6-1/40)}=N^{17/40}\).
For \(Q_n<q\le F\) a surviving denominator must
therefore contain atoms from **both** labels.
Then \(F_{a,q}=F_{b,q}=0\) in (11), since no atom
of one label can divide the other label or either
small variable in its free sums. Such denominators
contribute nothing to \(\Delta^{ij}\).

For \(q\le Q_n\) the expression \(-B+\Delta^{ij}\)
in (7), with discrete \(B\) and after replacement,
is exactly the sum over \(q\) of
\[
 b_q^z\left(- (n-1)K_{a,q}K_{b,q}
       +\int_{\gamma_n/q<|\beta|\le1/2}
             e(-n\beta)D^i_{a,q}(\beta)D^j_{b,q}(\beta)
                                                \,d\beta\right). \tag{12}
\]
Indeed the two \(D^0D^0\) subtractions combine on
the full period, giving \(n-1\) by orthogonality.
For the denominators retained,
\[
       h_q(a)h_q(b)=\mu(u)/\varphi(u) .
\]
Thus for all targets with just the even test the
first term in (12) cancels (9) exactly at the
main-term level. For unit, its coefficient after
summing over \(q\) and extracting \(-(n-1)/(ab)\)
is
\[
       2\,{\varphi(ab)\over ab}
          \sum_{\substack{u\mid ab\\ \omega(u)\le2}}
                         {1\over\varphi(u)}
                     =2+O(N^{-17/40}).
\]
This follows by completion over the 16 divisors,
since each omitted divisor has at least three atoms.
The total discrepancy \(O(N^{2-17/40}\mathfrak m)\)
is inside the error in (3). This accounts for the
entire area term.

## 5. Which endpoints survive?

For each denominator of (12), the coefficient in
\(D^0_{a,q}\) is \(K_{a,q}\). In \(D^1_{a,q}\) it
is also \(K_{a,q}\) if \(u\) contains an atom of
\(b\), by (11). Otherwise \(w=q/(q,a)\) equals
one or two. In this case the coefficients of
\(1,\log m\) in \(K_{a,q}+F_{a,q}(m)\) are both
\[
                         O(N^{-1/40}/a).                        \tag{13}
\]
We justify the smallness since it is specific to
the Vaughan choice.

Put \(D=d_a\); then \(D\gg N^{.08}\).
For \(w=1,2\) one has, with any fixed small \(\epsilon>0\),
\[
 \begin{split}
 A_w(D)&=\sum_{\substack{r\le D\\ w\mid r}}{\mu(r)\over r}
                                      \ll_\epsilon D^{-1/2+\epsilon},\\
 B_w(D)&=\sum_{\substack{r\le D\\ w\mid r}}{\mu(r)\log r\over r}
            =-{\mu(w)\over\varphi(w)}+O_\epsilon(D^{-1/2+\epsilon}).
 \end{split}                                                       \tag{14}
\]
Here only the conductor-one case of [D] is needed.
For details, the Dirichlet series for \(w=1,2\) before the
\(1/r\) weight and logarithm are \(1/\zeta(s)\)
and \(-1/((2^s-1)\zeta(s))\). For fixed
\(0<\delta<1/4\) their moduli on
\(1/2+\delta\le\Re s\le2\) are
\(O_{\delta,\epsilon}((2+|\Im s|)^\epsilon)\).
Indeed follow [A], (28), for \((s-1)\zeta(s)/(s+1)\):
this is nonzero in the open half-plane \(\Re s>1/2\),
polynomially bounded on the disks there by elementary
partial summation, with a bounded logarithm on the
inner disk. Borel--Carathéodory and three circles
as there bound its log on the smaller strip by
\(O_\delta((\log(3+|\Im s|))^{1-c_\delta})\) for
some \(c_\delta>0\); invert, restoring the bounded
factor \((s-1)/(s+1)\).
Truncated Perron at half-integers \(x\ge3\)
and height \(x^3\), from \(1+1/\log x\) to
\(1/2+\delta\), gives partial sums of the coefficients
\(O_\epsilon(x^{1/2+\epsilon})\) by choosing \(\delta\)
and the growth exponent sufficiently small. The
coefficients have modulus at most one, so truncation
costs \(O(x\log^2 x/x^3)\) at half-integers; horizontal
integrals are \(O_\epsilon(x^{-2+\epsilon})\).
There is no pole at one. Partial summation now gives
(14), using the values zero and derivatives
\(1,-1\), respectively, of the two series there.

Since \(q\mid ar\) is equivalent to \(w\mid r\)
and \(q\mid ars\) to \(w\mid rs\), (11) gives
\[
 \begin{split}
 a(K_{a,q}+F_{a,q}(m))
 &= {\mu(w)\over\varphi(w)}-\log(m/a) A_w(D)+B_w(D)\\
 &\qquad+\sum_{s\le D}{\Lambda(s)\over s}
                                      A_{w/(w,s)}(D).
 \end{split}
\]
This proves (13). Interchange \(a,b\) on the right.
If (13) occurs on either side, the product of any
two scalar coefficients, one from each side, is
\(O(N^{-1/40}/(ab\varphi(u)))\): when the left
is suppressed and \(u>1\), all atoms of \(u\)
belong to \(a\), so the right has
\(|h_q(b)|=1/\varphi(u)\), also with the Vaughan
choice. The case \(u=1\) needs no such factor.
The geometric and partial summation bounds of
Section 3 give \(O(L^2 q/\gamma_n)\) for the
tail integral without the scalar coefficients.
As \(q/\varphi(u)=O(1)\), all suppressed products
are negligible at the error in (3).

For the other terms the two sums after removal of
\(K_{a,q}K_{b,q}\) are ordinary geometric sums.
The real tail is
\[
 \begin{split}
 \int_{\gamma_n/q<|\beta|\le1/2}
       e(-n\beta)(D_n^{[0]}(\beta))^2\,d\beta
       ={q\over\pi^2\gamma_n}
                       +O\left(1+{q^2\over n\gamma_n^2}\right).
 \end{split}                                                       \tag{15}
\]
Indeed on the positive half the real integrand is
\(\cos(2\pi\beta)\sin^2(\pi n\beta)/\sin^2(\pi\beta)\).
Replace the ratio of the first and last factors
by \(1/(\pi\beta)^2+O(1)\), double, and integrate
the oscillatory term by parts. The relative error
is \(O(e^{-2X})\) by \(q\le 2Y e^{-2X}\) and
\(\gamma_n\asymp YL^2/N\).

In the unit case, after multiplication by
\(b_q^z K_{a,q}K_{b,q}\), the main term of (15) is
\[
    {t\over\pi^2 ab\gamma_n}\,
       {\varphi(ab)\over ab}{u\over\varphi(u)}
             ={t\over\pi^2 ab\gamma_n}
                          (1+O(N^{-(1/6-1/40)})).
\]
Each surviving odd divisor thus contributes \(1+2=3\)
in units of \(1/(\pi^2 ab\gamma_n)\) to leading order.
There are \(1+4+6=11\) subsets of at most two atoms.
If \(i=1\) the subset must meet the two atoms of
\(b\); if \(j=1\) it must meet the two atoms of \(a\).
A single requirement leaves seven subsets, both leave
four. With only the even test the empty subset is
the sole candidate and survives only for \(00\),
with the same leading contribution. Summing (12)
and subtracting unit from all now proves (3).

## 6. Inputs and distinctions

* [V] Note 70, *A square-root comparison between the two
  B22 long weights*, SHA-256
  9a15b1be4d1d872eeaa2e2f57723b278844aa3aad16936c93e9506a24e493b7e.
  [A] Note 69, *Two arithmetic comparisons for the signed
  B22 integral*, SHA-256
  e2766872185b2ed8976bf4e1d6ea3a290f3972fb63bf792a9d33a29b0a934ad1.
  These comparisons, and hence the results above, use
  [D], the external primitive Dirichlet critical-line
  theorem including conductor one, OpenAI family 384,
  commit 0a7d702ba75db81ba09de7600adeefcd637588c1. We did
  not rebuild this theorem here.
* [T] Note 66, *Three simultaneous gcd tests in the signed
  B22 integrals*, SHA-256
  2e624ec8f7d442bfc77013b2063e5cd583de6969ba33e1a657294934907118f5.
  Its (2) and (3) supply the squared bounds. Note 64r1,
  SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  supplies the Chebyshev input via (8).
* Note 67, SHA-256
  ed26af65f9dfc36a3ab3e6c05bb86464e0620c6dadd7d3cced4107121ac42370,
  already gives first moments on two off-diagonal lists
  for \(00\). Here we include the unit class, both
  mixed choices and the actual bilateral Vaughan
  branch, with cancellation of leading terms on these
  selected lists. There is no assertion of optimal
  logarithmic powers or of cancellation for individual
  targets, and no lower bound on the entire original
  residual.

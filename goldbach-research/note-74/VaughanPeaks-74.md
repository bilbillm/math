# Separated Fourier peaks for the two complete B22 residuals

**Research note 74.** 15 December 2026 UTC. AI-assisted paper draft.

We prove a lower bound of order \(N^{7/3}\) on the
sum of squares over even targets for the complete
bilateral Vaughan choice. Its large Fourier values
come from different denominators than those of the
von Mangoldt sum. In particular two independent
contrasts of the three symmetric long-weight choices
have a Gram matrix with **both** eigenvalues of power
\(7/3\). There is no extra short-label, gcd or
amplitude selection. We use the external primitive
Dirichlet critical-line theorem [D]. These results do
not prove pointwise cancellation or a full second
moment asymptotic.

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

**Theorem 1.** Use [D]. Uniformly for complex \(z,w\)
with \(|z|^2+|w|^2=1\), and for \(B=0\) or \(B=M\),
\[
 \sum_{\substack{N\le n\le2N\\2\mid n}}
           |z(V(n)-B(n))+w(S(n)-B(n))|^2
                \gg N^{7/3}.                                      \tag{2}
\]
For \(B=M\) the same sum is \(\lesssim N^{7/3}\).
In particular both eigenvalues of the unnormalized
Gram matrix of \(V-M,S-M\) have this power. For
real \(z,w\) and \(B=M\), each sign occurs with
magnitude at least \(N^{2/3-\epsilon}\) on at least
\(N^{1-\epsilon}\) even targets for all sufficiently
large \(N\), for each fixed \(\epsilon>0\).

The matching upper power is **not** asserted here
for \(B=0\); in that case the available upper bound
from [S], (4), has power \(19/8\), leaving a gap
\(1/24\).

**Theorem 2.** Use [D]. Put
\[
 a_0={221\over1536},\qquad \rho={5\over3}-a_0={2339\over1536}.
\]
For fixed \(0<\eta<35/1536\) and every fixed \(p\ge2\),
\[
 \begin{split}
 \sup_\xi|\widehat V(\xi)|&=N^{\rho+o(1)},\\
 \int_{|\widehat V|>N^{3/2+\eta}}|\widehat V|^p\,d\xi
                        &=N^{p\rho-1+2a_0+o(1)} .
 \end{split}                                                       \tag{3}
\]
At \(p=2\) the restricted integral is
\(\gg_\eta N^{7/3}\) without any loss. For
\(p\ge134/35\) the entire integral has the same
power as in (3); this includes \(p=4\), with
power \(1377/256\). These are moments in the
**Fourier** variable, not powers of the individual
target values. We do not obtain leading constants
for the full integrals.

## 2. Two endpoint values at a rational center

We give the argument for the new lower bound.
Set
\[
 U=N^{1/16},\qquad D_*=N^{125/1536},\qquad UD_*=N^{a_0}.
\]
Consider the following **denominators**, not restrictions
on the labels in (1):
\[
 \begin{split}
 P&=ur,\qquad \tfrac45U\le u\le\tfrac9{10}U,\qquad
                             u\ \text{odd and squarefree},\\
 D_*\exp(2h_N)&\le r\le N^{5/48},\qquad
             r\ \text{prime},\qquad 2P\le N^{1/6}.
 \end{split}                                                       \tag{4}
\]
In particular \(r>U_n\). At reduced \(t/P\), for
\(|\delta|\le1/(20N)\), [F] (Note 72), (4)–(6),
applied at the two parity translates gives
\[
 \widehat V(t/P+\delta)
     =\tfrac12\sum_{n=N}^{2N} e(n\delta)
                (H_{P,n}+H_{2P,n})+O_\epsilon(N^{3/2+\epsilon}).
                                                                    \tag{5}
\]
Here \(H_{q,n}\) is [F], (5), at \(11,w_n^*\).
The sum on the right uses **all** integers; the
second center has reduced denominator \(2P\).

For \(q=\nu P,\ \nu=1,2\), use the affine function
\[
 \begin{split}
 Z_q(a,z)&={h_q(a)\over a}
    -\sum_{\substack{j\le D(a)\\q\mid aj}}
                      {\mu(j)\over aj}(z-\log a-\log j)\\
    &\hspace{12mm}
    +\sum_{\substack{j,s\le D(a)\\q\mid ajs}}
                     {\mu(j)\Lambda(s)\over ajs},
       \qquad h_q(a)={\mu(q/(q,a))\over\varphi(q/(q,a))}.
 \end{split}                                                       \tag{6}
\]
There are real arguments
\(z_+=\log n,\ z_{-,q}=\log(q/\gamma_n)+O(1)\)
such that
\[
 H_{q,n}={q\over\pi^2\gamma_n}\sum_{a,b}^*
    \alpha_n(a)\alpha_n(b)Z_q(a,z_+)Z_q(b,z_{-,q})
                             +O_\epsilon(N^{1/3+\epsilon}).       \tag{7}
\]
In fact [F], (16)–(17), applies termwise, since
\(Z_q(a,\log m)\) is the scalar there. Put
\(\ell=\gamma_n/q,\ k=e(\beta)/(e(\beta)-1)\),
\(B_0=1,\ B_1=\sum_{m\le2N}\log(1+1/m)e(m\beta)\).
The two integrals
\[
 W_j=-2\pi^2\ell\int_{\ell<|\beta|\le1/2}k^2 B_j\,d\beta
\]
are real and satisfy
\(W_0=1+O(\ell L),\ W_1=\log(1/\ell)+O(1)\).
Indeed \(-k^2=(2\pi\beta)^{-2}+O(1/|\beta|)\).
The harmonic series expansion of \(-\log(1-e(\beta))\),
with tail \(O(1/(N|\beta|))\) and absolutely summable
coefficient differences, gives
\(\Re B_1=\log(1/|\beta|)+O(1)\) in this range.
Use \(|B_1|\ll L\) for the smaller term.
Take \(z_{-,q}=W_1/W_0\). The two cross terms are
equal after interchanging \(a,b\). The omitted \(W_0\)
multiplier and the integrated error cost within (7)
by [F], (14): for \(z=O(L)\)
\[
       \sum_a|\alpha_n(a)Z_q(a,z)|\lesssim 1/q,                   \tag{8}
\]
also for either affine coefficient. In particular
the integrated error is
\(\lesssim q^{-2}/(N\ell^2)\lesssim N^{1/3}\).

## 3. The average over the short coefficient

At fixed \(n\) change variables continuously from \(a\) to
\[
 x=\log(D(a)/r),\qquad a=F_n/(r^2 e^{2x}),\qquad
 \mathcal J=[-d,Y-d],\quad d=\log(r/\sqrt{F_n/n^{1/3}}),
 \quad Y={\log n\over24}.
\]
Here and below \(e^{2x}\) denotes the real exponential.
Up to endpoints \(\mathcal J\) is the exact range.
Write \(D=r e^x\). Throughout,
\[
 \begin{split}
 d&=\log(r/D_*)+O(1),\quad d\ge2h_N-O(1),\quad
       Y-d\ge(29/1536)\log N-O(1),\\
 D&\gg D_*,\qquad D\ll N^{63/512}<r^2
                      \quad\text{for large }N .
 \end{split}
\]
The final comparison holds with a fixed power margin.
For squarefree \(v\mid q\), put
\[
 \begin{split}
 G_v(x,z)&=-\sum_{j\le D}{\mu(j)(v,j)\over j}
                                 (z-\log a-\log j)\\
          &\quad+\sum_{j,s\le D}{\mu(j)\Lambda(s)\over js}(v,js),\\
 A_q(x,z)&=-\sum_{m\le U_n}{\mu(m)(q,m)\over m}
                                    G_{q/(q,m)}(x,z).
 \end{split}                                                       \tag{9}
\]
Uniformly for any subinterval \(J\subset\mathcal J\)
and \(|z|\ll L\),
\[
 q\sum_{a:\ x\in J}\alpha_n(a) Z_q(a,z)
                =2\int_J A_q(x,z)\,dx+O(N^{-1/100}).             \tag{10}
\]
Always use the label range of (1) on the discrete side.
For the first term of (6) use [P] (Note 73), (7):
the complete mean on multiples of \(m\) is zero
because \(q>U_n\); the error after multiplication by
\(q\) is \(\lesssim q N^{-3/16}\).
For the other terms expand \(\alpha_n\) at \(m\);
on fixing \(j,s\) the tests \(j,s\le D(a)\) just
shorten the interval. Multiples of \(m\) with
\(q\mid aj\) have density \((q,mj)/(qm)\), and
likewise with \(js\). Replacing such a sum weighted
by \(1/a\) or \((\log a)/a\) with its integral costs
\(O(LN^{-1/4})\) by unit discrepancy. Summing the
harmonic weights costs only \(L^{O(1)}\), so the
total normalized error is \(\lesssim q U N^{-1/4}\),
as required. Use \((q,mj)=(q,m)(q/(q,m),j)\) and
\(|da|/a=2\,|dx|\).

To handle composite \(u\) put
\(\sigma(u)=\sum_{\ell\mid u,\ \ell\ {\rm prime}}\ell^{-1/4}\).
For \(\sigma(u)\le1\) we have
\[
 \int_{\mathcal J}|A_q(x,z)+\mu(u)G_{\nu r}(x,z)|\,dx
                            \ll L\sigma(u),\qquad
 \int_{\mathcal J}|G_{\nu r}(x,z)|\,dx\ll L.                      \tag{11}
\]
All constants here are independent of \(u,r\).
This estimate lets us take a positive density of
first factors \(u\) rather than just primes.

For the proof, let \(\omega(v)\) count distinct prime
factors and put
\[
 m_v(t)=\sum_{\substack{j\le t\\(j,v)=1}}{\mu(j)\over j},
 \qquad R(v)=\prod_{\ell\mid v,\ \ell\ {\rm prime}}
                                   (1-\ell^{-3/4})^{-1}.
\]
By [F], (19)–(21), \(m_1(t)\ll t^{-1/4}\) for
\(t\ge1\) (use the estimate in terms of \(t\) alone).
Thus
\[
          |m_v(t)|\ll R(v)t^{-1/4}.                               \tag{12}
\]
Indeed convolve the unrestricted coefficients with
\(1/j\) on integers supported on the primes dividing
\(v\), then sum absolutely over that last factor.
In particular \(R(v)\le C^{\omega(v)}\) for an absolute \(C\).

We first claim
\[
        \int_{\mathcal J}|G_v(x,z)|\,dx\ll L C^{\omega(v)},        \tag{13}
\]
enlarging \(C\) as needed. Write
\(A'_v(D)=\sum_{j\le D}\mu(j)(v,j)/j\), the prime
here being a name, not a derivative. By the gcd identity,
\[
 A'_v(D)=\sum_{b\mid v,\ b\le D}
              {\varphi(b)\mu(b)\over b}m_b(D/b).
\]
Its absolute integral in \(x=\log(D/r)\) is
\(\ll C^{\omega(v)}\) by (12).
Inserting \(\log j\) costs at most \(O(L)\) in
this integral: for \(\log b\) this is immediate,
and the remaining log-weighted coprime sum up to
\(D/b\) is \(O(R(b))\) by partial summation.
For the second term in (9) use
\((v,s)A'_{v/(v,s)}(D)\) in the \(j\)-sum. Since
\(v\) is squarefree,
\[
 \sum_{s\le\max D}{\Lambda(s)\over s}(v,s)
                    \ll L+\sum_{\ell\mid v,\ \ell\ {\rm prime}}
                                   \log\ell\ll L,
\]
by Mertens' estimate and the geometric series on
each prime power. This proves (13).

For a nonzero summand in \(A_q\), write
\(m=(u/f)k\) where \(f=u/(u,m)\). Then \(f\mid u\),
\((k,u)=1\), and \(k\le U_nf/u\).
Since \(u>U_n/2\), the term for \(f=1\) consists
only of \(m=u\), yielding \(-\mu(u)G_{\nu r}\).
For \(f>1\), group also by \(b=(\nu,k)\).
Then \((q,m)=(u/f)b\), so the multiplier of
\(G_{(\nu/b)fr}\), up to sign, is
\[
        b\sum_{\substack{k\le U_nf/u\\(k,u)=1\\(\nu,k)=b}}
                       {\mu(k)\over k}\ll R(2u) f^{-1/4}.
\]
This is (12), separating odd and even \(k\)
when necessary. Now \(R(2u)\ll1\) for
\(\sigma(u)\le1\), and
\[
 \sum_{f\mid u,\ f>1} C^{\omega(f)} f^{-1/4}
                \le\exp(C\sigma(u))-1\ll\sigma(u).
\]
Together with (13) this proves (11).

## 4. A change of sign within one denominator

We evaluate \(G_{\nu r}\) on the two sides of \(D=r\).
Define
\[
 B_\nu(x)=\sum_{j\le\exp x}{\mu(j)(\nu,j)\over j},\qquad
 b_1=-1,\quad b_2=0.
\]
Then, uniformly for \(x\in\mathcal J,\ |z|\ll L\),
\[
 G_{\nu r}(x,z)=
 \begin{cases}
  b_\nu+O(N^{-1/100}),&x<0,\\
  (z-\log F_n)B_\nu(x)
            +O((1+x)\exp(-x/4)+N^{-1/100}),&x\ge0.
 \end{cases}                                                       \tag{14}
\]
Moreover
\[
  |B_\nu(x)|\ll\exp(-x/4)\ (x\ge0),\qquad
          \int_0^\infty B_\nu(x)\,dx=-b_\nu .                    \tag{15}
\]
Indeed \((2,j)=1+{\bf1}_{2\mid j}\); (12) or the
gcd identity gives the decay. The sum to infinity
with an extra \(\log j\) equals \(b_\nu\) by [F],
(21), since the full unrestricted value is \(-1\)
and the even part is \(1\). Its tail from \(\exp x\)
is \(O((1+x)\exp(-x/4))\) by partial summation,
which also gives (15) by integrating the step sum.

Here are details of (14). Put
\(J_\nu(x)=\sum_{j\le\exp x}\mu(j)(\nu,j)(\log j)/j\).
With \(D<r^2\), the extra terms in
\((r,j)=1+(r-1){\bf1}_{r\mid j}\) give
\[
 \begin{split}
  A'_{\nu r}(D)&=-B_\nu(x)+O(D^{-1/4}+r^{-1}),\\
  \sum_{j\le D}{\mu(j)(\nu r,j)\log j\over j}
         &=b_\nu-(\log r)B_\nu(x)-J_\nu(x)
                                  +O(L(D^{-1/4}+r^{-1})).
 \end{split}
\]
In fact \(j=rk\) forces \(k<r\), so that
\(\mu(rk)=-\mu(k)\); before approximation the
two subtracted parts have factor \(1-1/r\).
In the double sum in (9) first use \((\nu r,j)\)
in place of \((\nu r,js)\). This gives
\((\log D+O(1))A'_{\nu r}(D)\) by Mertens' first theorem.
The remaining terms can only come from powers of \(r\)
or, when \(\nu=2\), powers of \(2\). For the first,
the extra factor \(r-1\) on \(r\nmid j\) is multiplied
by at most \((\log r)/r\); the sum over \(j\) with
\(r\nmid j\), weighted by \(\mu(j)(\nu,j)/j\), is
\(O(D^{-1/4}+L/r)\) by (15) and absolute summation
on multiples of \(r\). For powers of \(2\), the extra
term is a bounded multiplier times
\[
       \sum_{\substack{j\le D\\2\nmid j}}{\mu(j)(r,j)\over j}
       =m_2(D)-(1-1/r)m_2(\exp x).
\]
Use (12), with the second sum zero for \(x<0\).
Combining, the principal expression is
\[
    b_\nu+(z-\log F_n+x)B_\nu(x)-J_\nu(x),
\]
since \(\log a+2\log D=\log F_n\).
The \(O(1)\) in Mertens' estimate contributes at most
\(O(|B_\nu(x)|+D^{-1/4}+r^{-1})\).
All polynomial errors are \(O(N^{-1/100})\);
(15) and the tail for \(J_\nu\) complete (14).

## 5. Restoring the moving separation gate

For \(q=\nu P\) put
\[
 I_\nu=\iint_{\substack{x,y\in\mathcal J\\ |x-y|>h_n}}
            G_{\nu r}(x,z_+)G_{\nu r}(y,z_{-,q})\,dx\,dy .
\]
In this change of variables the exact condition on
the labels is \(|x-y|>h_n\), not \(2h_n\).
Equations (7)–(11) give for \(\sigma(u)\le1\)
\[
 H_{q,n}={4\over\pi^2\gamma_n q}
        \left(I_\nu+O(L^2\sigma(u)+N^{-1/200})\right).             \tag{16}
\]
To see this, use (10) for each fixed second label:
the fiber is a union of at most two intervals.
The other discrete factor after multiplication by
\(q\) has absolute mass \(\lesssim1\) by (8).
Next interchange sum and integral and do the same
on the other side; the first integral has absolute
mass \(O(L)\) by (11). Replacing \(A_q\) by
\(-\mu(u)G_{\nu r}\) now costs \(O(L^2\sigma(u))\).
Here \(\mu(u)^2=1\). The error in (7) also fits
(16) since \(1/(\gamma_n q)\gg N^{1/2}/L^2\).

Put \(b=d-h_n>0\). We get
\[
 \begin{split}
 I_1&=b^2-b(\log n+\log(P/\gamma_n)-2\log F_n)+O(L),\\
 I_2&=O(L).
 \end{split}                                                       \tag{17}
\]
Indeed when both \(x,y<0\), the area times \(b_\nu^2\)
is \(b^2 b_\nu^2\). For \(x\ge0\) the allowed length
in the negative coordinate is \(b+\min(x,h_n)\).
By (14)–(15),
\[
 \begin{split}
 \int_0^{Y-d}G_{\nu r}(x,z)\,dx
             &=-b_\nu(z-\log F_n)+O(1),\\
 \int_0^{Y-d}x|G_{\nu r}(x,z)|\,dx&\ll L.
 \end{split}
\]
Thus the two mixed regions give the second term
for \(\nu=1\) in (17), and negligible terms for
\(\nu=2\). If both coordinates are nonnegative,
one exceeds \(h_n\); the absolute integral is
\(O(L^2\exp(-h_n/4)+L^3 N^{-1/100})=O(L)\).
The bounded error in \(z_{-,q}\) costs \(O(L)\)
in (17).

In particular the leading coefficient is negative:
\[
 I_1+\tfrac12 I_2
       =-b\left({419\over512}\log N+h_n+O(\log L)\right)+O(L).
                                                                    \tag{18}
\]
Here \(P=ur,\ \log u=(\log N)/16+O(1)\).
Subtracting \(b\) from the parenthesis in (17)
cancels \(\log r\), leaving the log coefficient
\(1+2/3+a_0-2(127/256)=419/512\).
The interaction between the constant region below
\(D=r\) and the nonconstant region above it has
not disappeared under the separation gate.

## 6. Many large values

Fix \(0<\eta<35/1536\), and choose
\[
       0<\theta_1<\theta_2<35/1536-\eta .
\]
In (4) take
\[
         D_* N^{\theta_1}\le r\le D_* N^{\theta_2},
              \qquad \sigma(u)\le\epsilon_0                      \tag{19}
\]
with a sufficiently small fixed positive \(\epsilon_0\).
The bound on \(2P\) is automatic for large \(N\).
By (16)–(18), uniformly in **all** targets,
\[
        H_{P,n}+H_{2P,n}\le-c\,N^{2/3}/P                          \tag{20}
\]
for a positive constant depending on \(\theta_1,\theta_2\).
Indeed \(b\ge(\theta_1/2)\log N\), the error
\(O(L^2\sigma(u))\) can be made small compared
with the main term, and \(\gamma_n\asymp N^{-2/3}L^2\).
Thus throughout \(|\delta|\le1/(20N)\),
\[
        |\widehat V(t/P+\delta)|\gg N^{5/3}/P>N^{3/2+\eta}        \tag{21}
\]
for sufficiently large \(N\), by taking real parts
in (5); \(\Re e(n\delta)\ge1/2\), and there is a
fixed power margin over the error.

There are \(\gg_{\epsilon_0}U\) admissible \(u\).
In fact, first remove prime factors through a large
fixed \(K\). By periodicity and Mertens' product theorem
a proportion \(\gg1/\log K\) remains in the stated
interval. A factor \(\ell^2,\ \ell>K\) costs
\(O(U/K)\) integers. The sum of \(\sigma\) from
primes above \(K\) over the full interval is
\(O(UK^{-1/4})\) by counting multiples. Taking \(K\)
large enough proves the assertion. We have
\(\varphi(P)\gg P\) by (19), and \(r\) is uniquely
determined as the largest prime factor. The sum of
\(1/r\) in (19) is bounded below by a positive
constant by the prime number theorem. The indicated
intervals about reduced fractions are disjoint
by rational spacing, so on their union \(E_V\),
\[
       \int_{E_V}|\widehat V|^2
          \gg N^{7/3}\sum_P{\varphi(P)\over P^2}
          \gg N^{7/3}.                                           \tag{22}
\]

For moments \(p>2\), choose instead primes \(u\)
in the same band and primes \(r\) in
\([D_*\exp(2h_N),2D_*\exp(2h_N)]\).
Now \(\sigma(u)=u^{-1/4}\), and \(b=h_N+O(1)\).
The main term of (18) has magnitude \(\gg L h_N\),
still dominating the errors of (16), (18). On
the corresponding intervals (5) gives
\[
         |\widehat V(t/P+\delta)|\gg
                    {N^{5/3}h_N\over P L}=N^{\rho-o(1)} .
\]
The prime number theorem gives \(N^{a_0+o(1)}\)
different denominators, each with \(N^{a_0+o(1)}\)
reduced numerators. This proves the required lower
powers in (3), including the supremum.

For the upper bounds the supremum is [F], (3).
On the large-value set of (3), [F], (4)–(6),
requires at least one of the two parity translates
to be near a reduced \(t/q\), \(q\le N^{1/6}\).
Choose the larger of the two transforms before
averaging, so its error is negligible. With \(\delta\)
the displacement of this translate, we obtain
\[
        |\widehat V|\lesssim N^\rho
         \min\left(1,{N^{a_0}\over q(1+N|\delta|)}\right).
\]
Integrate over the two sets of rational centers,
extending each displacement integral as an upper bound.
For \(p\ge2\) this gives at most
\[
 \lesssim N^{p\rho-1}\sum_{q\le N^{1/6}}q
     \min\left({N^{a_0}\over q},
                    \left({N^{a_0}\over q}\right)^p\right)
              \lesssim N^{p\rho-1+2a_0}.                         \tag{23}
\]
At \(p=2\) the last summation allows a log loss.
The complementary integral is bounded by [S], (4),
and Parseval by
\(\lesssim N^{(3/2+\eta)(p-2)+19/8}\).
We can choose \(\eta\) arbitrarily small to bound
the **full** integral up to an arbitrary small power
loss. The exponent difference at \(\eta=0\) is
\[
       p\rho-1+2a_0-\tfrac32(p-2)-19/8
                          ={35p-134\over1536}.
\]
This completes Theorem 2, including the endpoint
power but not an endpoint asymptotic.

## 7. Separation of the two directions

On \(E_V\) of (22), the other two transforms satisfy
\[
              |\widehat M|+|\widehat S|\lesssim N^{3/2}.           \tag{24}
\]
Indeed both denominators \(q=P,2P\) exceed every
\(U_n\). The factor with von Mangoldt long weight
uses just \(h_q(a)/a\) in [F], (5). Its sum
weighted by \(\alpha_n\) over any interval is
\(\lesssim N^{-3/16}\) by [P], (7).
Use this on the separated fibers; the other
affine coefficients have absolute mass
\(\lesssim1/q\) as in (8). The scalar integrals
are \(\lesssim q N^{2/3}\) by the geometric or
Abel bound in [F], Section 6. The resulting term
per target is \(\lesssim N^{23/48}\), which gives
(24) by [F], (6), on both translates.

In the other direction use the disjoint intervals
\(|\delta|\le1/(20N)\) about all reduced fractions
of odd squarefree denominators \(v\) with
\(4U/5\le v\le9U/10\); denote their union by \(E_S\).
Here [P], (9)–(12), gives
\[
   |\widehat S|\gg N^{77/48},\qquad
       \int_{E_S}|\widehat S|^2\gg N^{7/3}.
\]
Indeed \(v\le U_n<2v\), the two short sums are
\(\mu(v)/v,0\), respectively, and one may use
the positive density subset as in (19) to count
numerators. On these intervals [F], (3), bounds
\(|\widehat M|+|\widehat V|\lesssim N^{1601/1024}\),
strictly smaller in power than the first bound.

Now either \(|z|\ge1/\sqrt2\) or \(|w|\ge1/\sqrt2\).
Use (21), (24) on \(E_V\) in the first case, or
\(E_S\) in the second. In either case the indicated
large transform dominates the others uniformly.
Parseval gives (2). For \(B=M\), the upper
bound follows by the triangle inequality from
[T] (Note 70), (4), using both \(11-00\) and
\(01-00\). Its records take the divisors in
\(\alpha_n\) with coefficients \(-\mu(m)\) active
for \(n\ge m^{16}\), and two disjoint intervals
of the log ratio. Their spacing follows by comparing
integer cross products. Summing over the two
orientations costs at most an absolute factor in
the squared bound, and all classes are allowed.

For real coefficients and \(B=M\) let \(Z\) denote
the combination in (2). By the same [T], (3)–(4),
on even targets we have \(Z=A+E\) with real terms
satisfying
\[
       \max |A|\lesssim N^{2/3},\qquad
                  \sum |E|^2\lesssim N^2 .
\]
Here \(A\) uses the explicit short corrections of
[T], taking real parts if necessary.
Consequently \(\sum |A|^2\gg N^{7/3}\) and
for every fixed \(\delta_0>0\)
\(\sum |A|\gg_{\delta_0}N^{5/3-\delta_0}\).
Since \(\sum |E|\lesssim N^{3/2}\) and
\(|\sum Z|\lesssim N^{77/48}\) by [F], (3),
each sign of \(Z\) carries mass
\(\gg_{\delta_0} N^{5/3-\delta_0}\) for
\(\delta_0<1/16\). Choose also
\(2\delta_0<\epsilon\). Values below the stated
threshold cost \(O(N^{5/3-\epsilon})\) in absolute
sum. For either sign on the remaining set, bound
the contribution of \(E\) by its total absolute sum,
and that of \(A\) by the cardinality times
\(O_{\delta_0}(N^{2/3+\delta_0})\). This proves
the sign claim and Theorem 1.

## 8. Inputs and distinctions

* [D] is the external primitive Dirichlet critical-line
  theorem including conductor one, OpenAI family 384,
  commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  We cite it and do not claim a rebuild.
* [F] Note 72, SHA-256
  05427dd1be7090bb0f5b0083afe145f5078476ca35ea07067d95537dc6d289f9,
  gives the rational term, the upper powers and the
  conductor-one estimates. [P] Note 73, SHA-256
  ce97619d38166291356ca28aef0c2a300b0183cf0cbe47230e4439b8092a5258,
  already resolves the high Fourier values of \(S\),
  not those of \(V\). In particular its peaks alone
  do not force the lower bound for \(V\) or for \(V-M\).
* [S] Note 64r1, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  supplies the upper second moment. [T] Note 70, SHA-256
  9a15b1be4d1d872eeaa2e2f57723b278844aa3aad16936c93e9506a24e493b7e,
  gives the corrected comparisons. Note 71 studies
  selected lists, not the full contrasts in (2).
* For different ordinary Goldbach estimates see
  A. D. Droll, Hexagon 2611.01394v1, Lemma 3.2,
  and T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang,
  Hexagon 2612.01454v1, Theorem 1.1. Our transform
  is in the target variable of an already arc-restricted
  sum with two original short coefficients.

This gives neither a Goldbach nonrepresentation result
nor control of every individual residual.

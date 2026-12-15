# A fourth-moment crossover in the complete B22 Fourier sums

**Research note 75.** 15 December 2026 UTC. AI-assisted paper draft.

For the mixed long weight we prove the sharp Fourier
supremum power \(1601/1024\) and determine the power
of every fixed Fourier moment of order at least
\(256/65\). The fourth moment has the same power as
for the bilateral Vaughan choice. For linear combinations
of the two, the controlling exponent switches at four.
To isolate the smaller family of higher peaks, we
compare nearby prime and semiprime denominators on
the two sides of a moving odd squarefree jump.
We use the external primitive Dirichlet critical-line
theorem [D]. No independent extra assumption on
simplicity or derivatives at zeros is made.

## 1. Statement

Let \(N\le n\le2N\) be integers,
\(L=1+\log N,\ e(t)=\exp(2\pi i t)\), with
probability measure on the circle. Use
\[
 \begin{split}
 U_n&=\lfloor n^{1/16}\rfloor,\quad Q_n=\lfloor n^{1/3}\rfloor,\quad
 \gamma_n=256 Q_n\lfloor\log_2(n+2)\rfloor^2/n,\\
 F_n&=U_n\lfloor n^{111/256}\rfloor,\quad D(a)=\sqrt{F_n/a},
 \quad h_n=\tfrac12(1+\log n)^{3/50}.
 \end{split}
\]
Delete the union \(W_n\) of arcs of radius
\(\gamma_n/q\) at every reduced fraction with
\(q\le Q_n\). Put
\[
 \alpha_n(a)=-\sum_{j\mid a,\ j\le U_n}\mu(j),\qquad
 T_a^i(\theta)=\sum_{U_n<k\le n/a} R_a^i(k)e(ak\theta),
\]
where \(R_a^0=\Lambda\) and
\(R_a^1=\mu_{>D(a)}*\Lambda_{>D(a)}*{\bf1}\)
with Dirichlet convolution and constant one.
As in [V] (Note 74), take
\[
 \begin{split}
 X_{ij}(n)&=\sum_{a,b}^*\alpha_n(a)\alpha_n(b)
       \int_{\mathbb T\setminus W_n} e(-n\theta)
                              T_a^i(\theta)T_b^j(\theta)\,d\theta,\\
 M&=X_{01}=X_{10},\qquad V=X_{11},\qquad
 \widehat X(\xi)=\sum_{\substack{N\le n\le2N\\2\mid n}}
                                      X(n)e(n\xi).
 \end{split}                                                       \tag{1}
\]
The star means **all** ordered pairs
\(n^{1/4}<a,b\le n^{1/3}\) with
\(|\log(b/a)|>2h_n\). There are no further tests,
and no offset is omitted. A bound denoted by
\(\lesssim\) allows \(O_\epsilon(N^\epsilon)\)
for every fixed \(\epsilon>0\).

Write
\[
 \begin{split}
 u&=1/16,\qquad d=(127/256-1/3)/2=125/1536,\\
 \rho&=5/3-u-d/2=1601/1024,\qquad
 \rho_V=5/3-u-d=2339/1536,\\
 E_M(p)&=p\rho-1+2u,\qquad
 E_V(p)=p\rho_V-1+2(u+d).
 \end{split}
\]

**Theorem 1.** Use [D]. Then
\(\sup_\xi|\widehat M(\xi)|=N^{\rho+o(1)}\).
For every fixed \(p\ge2\) and \(0<\eta<65/1024\),
\[
   \int_{|\widehat M|>N^{3/2+\eta}}|\widehat M|^p\,d\xi
                                      =N^{E_M(p)+o(1)}.          \tag{2}
\]
For \(p\ge256/65\) the **entire** Fourier integral
has this power. For fixed nonzero complex \(z,w\)
and \(p\ge256/65\),
\[
     \int_{\mathbb T}|z\widehat M+w\widehat V|^p\,d\xi
                 =N^{\max(E_M(p),E_V(p))+o(1)}.                  \tag{3}
\]
In particular the dominating power below four is
that of \(V\), and above four that of \(M\).
At four both powers are \(1377/256\), and they do
not cancel. This is not a fourth moment of individual
target values. We do not give leading constants or
determine the entire second moment.

The upper bounds come first. By [F] (Note 72), (3),
the supremum has the required upper power. At the
two parity translates \(\xi,\xi+1/2\), [F], (4)–(6),
gives at most one packet per translate, with error
\(\lesssim N^{3/2}\). A packet at reduced \(t/q\)
is the sum of \(H^{01}_{q,n}\) over all integer
targets, modulated by the displacement, with the
original weights of (1); we suppress the weights
in the notation of [F], (5). By [F], Section 6,
\[
            |H^{01}_{q,n}|\lesssim N^{\rho-1}
                           \quad(q\le N^{1/6}).                  \tag{4}
\]
If \(q>(2N)^u\) the packet is
\(\lesssim N^{3/2}\): [P] (Note 73), (7),
on the von Mangoldt side gives
\(\lesssim N^{-3/16}\) on each separated fiber
since the mean is zero; the other mass is
\(\lesssim1/q\), and the scalar kernel is
\(\lesssim q N^{2/3}\). This is the argument
of [V], (24).

Thus on the set in (2) one can bound by the
packets for \(q\le(2N)^u\). There are \(O(N^{2u})\)
centers. Extend each packet integral to the whole
circle. Its second moment is \(\lesssim N^{2\rho-1}\)
by (4) and Parseval, and its maximum is
\(\lesssim N^\rho\), giving the upper bound in (2).
[S], (4), and [T], (4), on the original records
as in [V], Section 7, give
\(\sum_{n=N}^{2N}|M(n)|^2\lesssim N^{19/8}\)
by comparison with \(X_{00}\). Taking \(\eta\)
arbitrarily small proves the full upper power when
\[
         E_M(p)-\tfrac32(p-2)-19/8=(65p-256)/1024\ge0.          \tag{5}
\]

## 2. Local control of a Möbius sum

We prepare two facts, including a lower estimate
valid at every sufficiently large scale. For
\(b\ge1\), let
\[
 m_b(y)=\sum_{\substack{j\le y\\(j,b)=1}}\mu(j)/j,\quad
 T_b(y)=\int_y^\infty m_b(v)\,{dv\over v},\quad
 E_b(t)=\exp(t/2)m_b(\exp t).
\]
In this scalar notation \(b\) is an integer, and
\(T_b(y)\) is distinct from the waves in (1).
For \(b=1,2\), the signal vanishes at negative
arguments, and is \(O_\epsilon(\exp(\epsilon t))\)
at positive ones by [F], (19)–(21).
Its Laplace transform on \(\Re s>0\) is
\[
 D_b(s)=
 {1\over(s-1/2)\zeta(s+1/2)}
                    \prod_{\ell\mid b,\ \ell\ {\rm prime}}
                        (1-\ell^{-s-1/2})^{-1}.                   \tag{6}
\]
This follows first by absolute convergence and
then by continuation. On every fixed line
\(0<\sigma<1/4\), [D] at conductor one as in
[F], Section 5, gives
\(|D_b(\sigma+i t)|\ll_{\sigma,\epsilon}
 (1+|t|)^{-1+\epsilon}\).

For \(N^{-1/1000}\le l\le 1/10\) we have
\[
 \int_{L/100}^{L/5}
       \sup_{|v|\le l}|E_b(t+v)-E_b(t)|^2\,dt\lesssim l
                  \qquad(b=1,2).                                 \tag{7}
\]
For a fixed shift \(\Delta\) with \(|\Delta|\le 1\),
Plancherel applied to the exponentially damped signal
bounds the integrated square on the slightly enlarged
interval by
\[
 \ll_{\sigma,\epsilon} N^{2\sigma}
       \int_{\mathbb R}
        {\min(1,|\Delta|^2(1+|\tau|)^2)\over
                           (1+|\tau|)^{2-2\epsilon}}\,d\tau
 \ll_{\sigma,\epsilon} N^{2\sigma}|\Delta|^{1-2\epsilon}
\]
for \(0<\epsilon<1/4\). Chain the shifts on dyadic
meshes \(l/2^j\) down to a step between
\(N^{-3}/2\) and \(N^{-3}\). At each level sum the
squared increments over \(O(2^j)\) subintervals;
their total integral is \(\lesssim l\), taking
\(\sigma,\epsilon\) arbitrarily small. Cauchy
over \(O(L)\) levels costs only logs. On the final
mesh the residual displacement crosses at most
one summand, a jump of size \(O(N^{-1/200})\),
and the smooth multiplier changes by
\(O_\epsilon(N^{-3+\epsilon})\) in the signal.
This proves (7).

Let \(Y=(\log n)/24\), and define
\[
 \begin{split}
 W(x)&=(x-h_n)_+ + (Y-x-h_n)_+
                              \quad(0\le x\le Y),\\
 B(t)&=\int_0^Y W(x)\exp(-x/2) E_1(t+x)\,dx,\\
 B^*(t)&=\int_0^\infty \exp(-v/2) B(t+v)\,dv .
 \end{split}                                                       \tag{8}
\]
Here \(r_+=\max(0,r)\) when applied to a real
argument. The dependence of \(B,B^*\) on \(n\)
is through \(Y,h_n\). The hypothesis \(n\asymp N\)
is enough for the following estimates. On
\([L/100,L/5]\), these functions have supremum
and Lipschitz constant \(\lesssim1\). This follows
by translating the piecewise smooth kernel, of
variation \(O(L)\), and the growth bound for \(E_1\).
For \(B^*\) the same proof uses exponential decay
at infinity. The estimates hold as well with
\(E_2\), and with a fixed translation of \(t\).
Changing \(\log n\) by \(\Delta=O(1)\) costs
\(\lesssim|\Delta|\) by the formula for \(W\).

On **any** subinterval of \([L/100,L/5]\)
with length at least \(cL\), \(c>0\) fixed,
\[
 \int |E_1(t)|\,dt\gg_c 1,\qquad
       |B(t_*)|\gg_c L,\qquad |B^*(t_*)|\le4|B(t_*)|              \tag{9}
\]
for some \(t_*\) in its middle three quarters.
Here is a proof without a simplicity assumption.
Fix a zero \(1/2+i\gamma\) of \(\zeta\) of
multiplicity \(k\ge1\); its existence is classical.
For \(E_1\), or \(B\), integrate against
\[
 {1\over\sqrt{4\pi\kappa L}}\exp\left(
       -{(t-T)^2\over4\kappa L}-i\gamma t\right)
\]
on the real line, \(T\) the interval midpoint,
\(\kappa>0\) sufficiently small depending on \(c\).
With \(K(s)=1\), or respectively
\(K(s)=\int_0^Y W(x)\exp((s-1/2)x)\,dx\),
the result equals
\[
 {1\over2\pi i}\int_{\Re s=\sigma}D_1(s)K(s)
      \exp\big(T(s-i\gamma)+\kappa L(s-i\gamma)^2\big)\,ds .      \tag{10}
\]
Use Fourier inversion of the Gaussian against the
absolutely integrable damped signal and then (6).
Choose a fixed rectangle about \(i\gamma\) free
of all other poles. Move the part of the vertical
line inside it to a fixed small negative real part,
crossing this pole. For precision take height
\(2h\) centered at \(\gamma\) and left edge
\(-b\), both \(h,b\) small and fixed, with
\(0<\sigma<b<h/2\). On the left the exponent
has real part \(\le-bT+\kappa L b^2\). On
the horizontal edges it is at most
\(\sigma T-\kappa L(h^2-b^2)\); take
\(\kappa\) small first, then \(\sigma\) still
smaller. These contributions and the unshifted
tails in (10) are exponentially small by (6)
and \(|K|\ll L\).

At the pole, in the second case,
\(K(i\gamma)=Y/(1/2-i\gamma)+O(h_n+1)\)
and each fixed derivative is \(O(L)\).
Thus the residue is asymptotic to
\[
      {c_{-k}K(i\gamma) T^{k-1}\over(k-1)!}
\]
with \(c_{-k}\ne0\) the leading Laurent coefficient
of \(D_1\). Terms involving the quadratic exponent
in place of two linear factors have one lower power
of \(L\). The real-variable Gaussian tails outside
the middle half of the interval are exponentially
small by the subexponential bounds above, taking
the growth exponent small enough. This proves
the first claim in (9) and gives a \(t_0\) in the
middle half with \(|B(t_0)|\gg_c L\). Maximize
\(\exp(-(t-t_0)/4)|B(t)|\) over \(t\ge t_0\).
By the same growth bound the maximizer stays in
the middle three quarters. It satisfies the last
two assertions of (9), by integration in (8).

## 3. The local coefficient for the mixed choice

Here and below allow any odd squarefree \(P\le N^u\)
with at most two prime factors, each \(>N^{1/40}\).
We need only \(P\) a prime or a product of two
distinct primes, and use \(q=\nu P,\ \nu=1,2\).
For the present section write
\[
 U=n^u,\qquad D_0=\sqrt{F_n/n^{1/3}},\qquad
 K=U/P,\qquad x=\log(D(a)/D_0).
\]
Thus \(D_0\asymp N^d,\ 0\le x\le Y\) with the
endpoint convention of (1). For the even projection
set
\[
 \begin{split}
 H(P,n)&=H^{01}_{P,n}+H^{01}_{2P,n},\\
 \mathcal H(P,n)&={\pi^2\gamma_n U\sqrt{D_0}\over4}H(P,n),\\
 C_q&=\tfrac12\big(\log n+\log(q/\gamma_n)
             -\log(2\pi)-1-\gamma_E\big)-\log F_n+\gamma_E ,
 \end{split}                                                       \tag{11}
\]
where \(\gamma_E\) is Euler's constant.

Use \(m_b,T_b\) of Section 2, and define
\[
 \begin{split}
 g_b(y,C)&=-C m_b(y)+T_b(y),\\
 G_1^*(y,C)&=g_1(y,C),\\
 G_2^*(y,C)&=g_1(y,C)-\tfrac12 g_2(y/2,C)+(\log2)m_2(y),\\
 \mathcal B_b(t,C)&=\exp(t/2)\int_0^Y
                  W(x)G_b^*(\exp(t+x),C)\,dx .
 \end{split}                                                       \tag{12}
\]
In particular \(\mathcal B_1(t,C)=-C B(t)+B^*(t)\)
by (8). Both \(\mathcal B_b\) have supremum and
Lipschitz bounds \(\lesssim1\) in \(t,C,\log n\)
on the preceding \(t\)-range and \(|C|\ll L\).
Indeed all the expressions are finite combinations
as in (8), also allowing \(E_2\) and the shift
\(-\log 2\). Define
\[
 \begin{split}
 \tau_\nu(y)&=\mu(\nu)\sqrt y\,m_\nu(y/\nu),\\
 a_{\nu,b}(y)&=b\sqrt y
     \sum_{\substack{j\le y\\(j,\nu)=b}}\mu(j)/j,\qquad b\mid\nu .
 \end{split}
\]
Here \(\tau_\nu\) is not a divisor function.
In particular \(a_{1,1}(y)=E_1(\log y)\);
\(a_{2,1},a_{2,2}\) are the odd and even parts,
\(E_2(\log y),-2^{1/2}E_2(\log(y/2))\).

We claim the uniform expansion
\[
 \mathcal H(P,n)
  =\sum_{\nu=1,2}{\tau_\nu(K)\over\nu}
       \sum_{f\mid P}\sum_{b\mid\nu}
          a_{\nu,b}(K f)\,
          \mathcal B_{\nu/b}(\log(D_0/f),C_{\nu P})
                             +O(N^{-1/300}).                     \tag{13}
\]
We give the details since the separation of the
two parity terms will matter.

First, for [V], (6), write \(Z_q(a,z)\) for the
affine coefficient and \(h_q(a)/a\) for its
von Mangoldt counterpart. In the notation of [V],
Section 2, the endpoint formula for the mixed
choice gives
\[
 H^{01}_{q,n}={q\over\pi^2\gamma_n}
   \sum_{a,b}^*\alpha_n(a)\alpha_n(b)
          {h_q(a)\over a} Z_q(b,C_q+\log F_n-\gamma_E)
                       +O_\epsilon(N^{1/3+\epsilon}).             \tag{14}
\]
To see the needed constant term, put
\(\ell=\gamma_n/q\), \(k=e(\beta)/(e(\beta)-1)\),
\(B_0'=1,\ B_1'=\sum_{j\le2N}\log(1+1/j)e(j\beta)\)
and \(W_i'=-2\pi^2\ell
\int_{\ell<|\beta|\le1/2} k^2 B_i'\,d\beta\).
Then \(W_0'=1+O(\ell L)\) and
\[
 {W_1'\over W_0'}=\log(1/\ell)-\log(2\pi)-1-\gamma_E
                   +O(\ell L^2+1/(N\ell)).
\]
Indeed \(\sum_{j\ge1}(\log(1+1/j)-1/j)=-\gamma_E\);
twisting these differences changes the sum by
\(O(|\beta|\log(2/|\beta|))\).
The real part of the harmonic series is
\(-\log(2|\sin(\pi\beta)|)\), with truncation
error \(O(1/(N|\beta|))\). Integrate against
\(-k^2=(2\pi\beta)^{-2}+O(1/|\beta|)\) as in
[V]. In the two cross terms of [F], (17), the
affine argument on the Vaughan side is evaluated
once at \(\log n\) and once at \(W_1'/W_0'\).
Averaging gives (14). The errors fit by [F], (14),
as in [V], (7)–(8).

Here is the short-coefficient average of \(Z_q\).
With \(D=D(a)=D_0\exp x\), define
\[
 \begin{split}
 G_v&=-\sum_{j\le D}{\mu(j)(v,j)\over j}
                                    (z-\log a-\log j)
           +\sum_{j,s\le D}{\mu(j)\Lambda(s)\over js}(v,js),\\
 A_q&=-\sum_{m\le U}{\mu(m)(q,m)\over m}
                         (G_{q/(q,m)}+{\bf1}_{q\mid m}).
 \end{split}                                                       \tag{15}
\]
For any interval \(J\) of the log variable \(x\)
inside the label range we have
\[
 \begin{split}
 q\sum_{a:\ x\in J}\alpha_n(a){h_q(a)\over a}
     &=-2|J|\mu(q)m_q(U/q)+O_\epsilon(N^{-1/8+\epsilon}),\\
 q\sum_{a:\ x\in J}\alpha_n(a)Z_q(a,z)
     &=2\int_J A_q\,dx+O_\epsilon(N^{-1/8+\epsilon}).
 \end{split}                                                       \tag{16}
\]
In these formulas \(m_q\) always means the coprime
sum of Section 2. For the first assertion use [P],
(7), noting \(q\ll N^u\), \(|da|/a=2|dx|\) and
squarefreeness. For the second, the added indicator
in (15) gives exactly that first mean. The rest is
the proof of [V], (10): at fixed \(j,s,m\) the
density of multiples of \(m\) with \(q\mid ajs\)
is \((q,mjs)/(qm)\); similarly without \(s\).
The discrepancy at this step costs
\(\lesssim q U N^{-1/4}\lesssim N^{-1/8}\)
after the harmonic sums. This proof allows any
endpoint conventions.

We next approximate (15). For \(v\mid q\) and
\(z=C+\log F_n-\gamma_E\), uniformly with
\(|C|\ll L\), we have
\[
 G_{e f}+{\bf1}_{e f=1}
       =\mu(f)G_e^*(D/f,C)
            +O(N^{-1/125}\sqrt{f/D}),\qquad
                 e\mid\nu,\ f\mid P .                            \tag{17}
\]
For this calculation let
\[
 \begin{split}
 A_v'&=\sum_{j\le D}\mu(j)(v,j)/j
               =\sum_{k\mid v} b_k m_k(D/k),\\
 b_k&=\mu(k)\varphi(k)/k,\qquad
 L_\ell(D)=\sum_{\ell^i\le D,\ i\ge1}(\log\ell)/\ell^i .
 \end{split}
\]
Here and below \(\ell\) in \(L_\ell(D)\) is prime.
The identity for \(A_v'\) follows by expanding
\((v,j)\) as a sum of totients. For the log-weighted
sum, the corresponding expression is
\[
 \sum_{j\le D}{\mu(j)(v,j)\log j\over j}
     =(\log D) A_v'-{\bf1}_{v=1}+\sum_{k\mid v} b_k T_k(D/k).
\]
In fact \(\int_1^\infty m_k(y)\,dy/y=k/\varphi(k)\)
by the derivative at one of the reciprocal zeta
function with factors at \(k\) removed. Convergence
follows from [F], (19)–(21), or the convolution
below. Use partial summation and
\(\sum_{k\mid v}\mu(k)={\bf1}_{v=1}\).
Also
\(\sum_{s\le D}\Lambda(s)/s=\log D-\gamma_E+
O_\epsilon(D^{-1/2+\epsilon})\) under [D] at
conductor one: apply partial summation to the
classical RH bound \(\sum_{s\le x}\Lambda(s)
=x+O(\sqrt x\log^2(2x))\) and identify the constant
at the pole of \(-\zeta'/\zeta\). Since
\((v,j\ell^i)=\ell(v/\ell,j)\) when \(\ell\mid v\),
(15) becomes
\[
 \begin{split}
 G_v+{\bf1}_{v=1}&=\sum_{k\mid v} b_k g_k(D/k,C)\\
 &\quad+\sum_{\ell\mid v,\ \ell\ {\rm prime}}
        L_\ell(D)\big(\ell A'_{v/\ell}-A'_v\big)
            +O_\epsilon(D^{-1/2+\epsilon}|A'_v|).
 \end{split}                                                       \tag{18}
\]
We used \(\log a+2\log D=\log F_n\).

For \(k\mid q,\ y\ge1\) in fixed polynomial
ranges, \(|m_k(y)|+|T_k(y)|\lesssim y^{-1/2}\).
Removing the odd primes of \(k\) from these coprimality
conditions costs \(\lesssim N^{-1/80}y^{-1/2}\).
Indeed, convolve as for [V], (12), with exponent
\(1/2-\epsilon\), using the geometric series on
the at most two odd primes, all above \(N^{1/40}\).
For \(T_k\) integrate the estimate with the loss
\(O_\epsilon(y^\epsilon)\). Consequently
\(|A'_v|\lesssim\sqrt{v/D}\). In (18) with \(v=e f\),
terms \(k\) missing any prime of \(f\), and the
terms with \(\ell\mid f\), each cost
\(\lesssim N^{-1/80}\sqrt{f/D}\), using
\(L_\ell(D)\ll(\log\ell)/\ell\). In the remaining
terms use \(b_f=\mu(f)(1+O(N^{-1/40}))\) and,
if applicable, \(b_{2f}=-b_f/2\). For \(e=2\)
we have \(L_2(D)=\log2+O(1/D)\) and
\[
   2A_f'-A'_{2f}
    =\mu(f)m_2(D/f)+O_\epsilon(N^{-1/80+\epsilon}\sqrt{f/D}),
\]
since \(m_1(y)+m_2(y/2)/2=m_2(y)\).
All arguments \(D/k\gg N^{d-u}\) are large.
This proves (17).

Finally group \(m=(P/f)j\) with
\(f=P/(P,m)\) and \(b=(\nu,j)\), as in [V], (11).
For nonzero terms \((j,P)=1,\ j\le K f\),
\((q,m)=(P/f)b\). Since
\(\mu(P/f)\mu(f)=\mu(P)\), (17) gives
\[
 A_{\nu P}=-\mu(P)\sum_{f\mid P}\sum_{b\mid\nu}
       {a_{\nu,b}(K f)\over\sqrt{K f}}G^*_{\nu/b}(D/f,C)
                      +O(N^{-1/160}/\sqrt{K D}).                 \tag{19}
\]
Here the sum on \(j\) with the \(b\)-condition
is bounded by \(\lesssim1/\sqrt{K f}\), and
dropping \((j,P)=1\) costs
\(\lesssim N^{-1/80}/\sqrt{K f}\) as above.
The first mean in (16) likewise uses
\(\mu(P)\tau_\nu(K)/\sqrt K\) in place of
\(\mu(q)m_q(U/q)\), up to
\(\lesssim N^{-1/80}/\sqrt K\) (including zero
sums with argument below one).

Use (16) on the two fibers of (14), one side
then the other as in [V], Section 5. The normalized
absolute masses are \(\lesssim1\) by [V], (8),
and the continuous averages satisfy the same
bound by (19) and the first mean. The error
\(\lesssim N^{-1/8}\) can absorb the normalization
factor \(K\sqrt{D_0}\ll N^{u+d/2}\) since
\(u+d/2<1/8-1/100\). For fixed \(x\)
the other allowed length in this coordinate is
exactly \(W(x)\). Inserting (19), (14) now gives
(13), with the factor \(1/\nu\) from \(q=\nu P\)
and the two factors of 2 from (16).

## 4. Two differences across an odd jump

Take \(0<\lambda<10^{-6}\) fixed and put
\(h=N^{-20\lambda}\). Choose \(n_0\) in
\([1.1N,1.9N]\) a fixed positive fraction of \(N\)
away from all jumps of \(\lfloor\log_2(n+2)\rfloor\);
this is possible by the spacing of the jumps.
Use integral \(n_0\), and set \(U_0=n_0^u\),
\(D_{00}=\sqrt{F_{n_0}/n_0^{1/3}}\).
Use the two common sets of integer targets
\[
       I_\pm=\{n:\ \pm\log(n/n_0)\in[100h,200h]\}.
\]
They have cardinalities comparable with \(Nh\).
Say that a denominator \(P\) is large if it is
in the range of Section 3, is prime or a product
of two distinct primes, satisfies \(P\ge N^{u-5\lambda}\),
and for at least one of these two intervals \(I\),
\[
             \left|\sum_{n\in I}H(P,n)\right|
                             >N^{\rho-26\lambda}.                 \tag{20}
\]
We prove that there are at least \(N^{u-45\lambda}\)
large denominators.

Suppose to the contrary that there are fewer.
For any denominator of the indicated type and size
that fails (20), we have
\[
      \left|{1\over |I|}\sum_{n\in I}\mathcal H(P,n)\right|
                          \lesssim N^{-6\lambda}                 \tag{21}
\]
on both intervals. In fact the multiplier in (11)
is \(\asymp L^2 N^{1-\rho}\) and changes by relative
\(O(h)\) there, even between the two intervals:
the fixed floor-power errors are \(o(h)\) and the
base-two log floor does not change. Use (4) for
the cost of this variation.

In the variable \(x\) now denoting a logarithm of
a prime factor, let
\[
 \begin{split}
 J&=[(u/2-2\lambda)\log N,(u/2-\lambda)\log N],\\
 t(x)&=\log U_0-x,\qquad s(x)=\log D_{00}-x,\\
 A(x)&=E_1(t(x)),\qquad
 C(v)=\tfrac12(\log n_0+v-\log\gamma_{n_0}
       -\log(2\pi)-1-\gamma_E)-\log F_{n_0}+\gamma_E .
 \end{split}
\]
Both \(t(x),s(x)\) are in \([L/100,L/5]\)
even for the small perturbations used below.
A point \(x\) is **coarse good** if, for \(b=1,2\)
and \(c=0,-\log2\), the change of
\(E_b(t(x)+c)\) under every argument shift of
size at most \(100 N^{-\lambda}\) is at most
\(N^{-\lambda/8}\). It is **fine good** if the
analogous assertion holds for shifts at most
\(40h\) with bound \(N^{-5\lambda}\).
On \(J\) enlarged by one unit at each end the
bad sets have respective lengths
\[
             \lesssim N^{-3\lambda/4},\qquad
             \lesssim N^{-10\lambda}                            \tag{22}
\]
by (7). The fixed constants in the shift radii may
be enlarged if needed.

The consequence of (21) we will use is the relation
\[
 \begin{split}
 &\left| A(x)\mathcal B_1(s(y),C(x+y))
         + A(y)\mathcal B_1(s(x),C(x+y))\right|
                             \lesssim N^{-\lambda/8}              \tag{23}
 \end{split}
\]
for **every** pair of coarse good \(x,y\in J\),
including \(x=y\). Here and in this relation (8)
and (12) use \(n_0\).

To prove it, put \(K_0=U_0\exp(-x-y)\), between
\(N^{2\lambda}\) and \(2N^{4\lambda}\). There is
an odd squarefree integer \(j\) with
\(|j-K_0|\le 20\sqrt{K_0}\) for sufficiently large
\(N\). Indeed the count up to \(X\) is
\[
    {X\over2}\prod_{\ell>2}(1-1/\ell^2)+O(\sqrt X)
\]
over odd primes: expand squarefreeness by
\(\sum_{r^2\mid m}\mu(r)\) and count odd multiples
for odd \(r\le\sqrt X\). The absolute error is
at most \(2\sqrt X\) for large \(X\), sufficient
for the stated interval. Choose \(x',y'\) with
\[
 x'+y'=\log(U_0/j),\qquad
 |x'-x|\le N^{-4\lambda},\qquad |y'-y|\le 30 N^{-\lambda}
\]
that are both fine good. This is possible by the
fine estimate of (22), varying \(x'\) and reflecting
to \(y'\) on the indicated line.

Take primes \(r,s\) with
\(\log r\in[x',x'+h]\), \(\log s\in[y',y'+h]\),
and a prime \(P'\) with
\(\log P'\in[x'+y',x'+y'+h]\).
We can choose \(r\ne s\) so that neither \(P=rs\)
nor \(P'\) satisfies (20). Indeed each log interval
at \(t\) here contains \(\gg h\exp(t)/L\) primes by
the RH prime number theorem (the interval length
dominates the square-root error by a fixed power).
There are \(\gg N^{u-44\lambda}/L^2\) distinct
products, even on deleting repeated primes and
dividing by two for order, and
\(\gg N^{u-24\lambda}/L\) prime choices.
They are all in the ranges of (20) for sufficiently
large \(N\), so the contrary assumption suffices.
These are choices of frequencies only.

For \(n\) in either interval the values \(K=U/P\)
and \(K'=U/P'\) are both within \(O(jh)\) of \(j\);
they lie strictly above it on \(I_+\) and strictly
below on \(I_-\). Indeed the logarithmic change
of \(U\) has magnitude at least \(100h/16\), while
the denominator log error is at most \(2h\).
In particular \(jh=o(1)\). For a real \(v\) write
\(\tau_\nu(j^\pm)\) for the corresponding one-sided
limits. Thus on \(I_\pm\),
\[
 \tau_\nu(K),\ \tau_\nu(K')
       =\tau_\nu(j^\pm)+O_\epsilon(hN^\epsilon)
\]
in the sense that each has the stated approximation;
similarly for the \(a_{\nu,b}\) at \(K,K'\).
All these functions are \(\lesssim1\) and only
the square-root prefactor changes on either side.

First subtract the two expansions (13) for \(P\)
and \(P'\) at the same \(n\). The terms \(f=1\)
cancel up to \(\lesssim h\) by the preceding observation
and the Lipschitz bounds in (12).
The terms \(f=P\) and \(f=P'\) do so as well:
\(K P=K'P'=U\) exactly, and the argument of
\(\mathcal B\) changes only by \(O(h)\).
For \(P=rs\) the two remaining terms \(f=s,r\)
have \(K f=U/r,U/s\) respectively.
On either interval, the fine good property permits
freezing each such \(a_{\nu,b}\) at
\(\exp(t(x')),\exp(t(y'))\), respectively,
with error \(\ll N^{-5\lambda}\), since the
log argument changes by at most \(14h\).
Freeze the corresponding \(\mathcal B\) at
\(s(y'),s(x')\), with \(C_{\nu P}\) replaced by
\(C(x'+y'+\log\nu)\) and \(n\) by \(n_0\),
at cost \(\lesssim h\) by (12).
Thus the difference on \(I_\pm\) is
\[
 \begin{split}
 \mathcal H(P,n)-\mathcal H(P',n)
   &=\sum_{\nu=1,2}{\tau_\nu(j^\pm)\over\nu}\,R_\nu
                                      +O_\epsilon(N^{-5\lambda+\epsilon}),\\
 R_\nu&=\sum_{b\mid\nu}\Big[
       a_{\nu,b}(\exp(t(x')))
            \mathcal B_{\nu/b}(s(y'),C(x'+y'+\log\nu))\\
      &\hspace{18mm}+a_{\nu,b}(\exp(t(y')))
            \mathcal B_{\nu/b}(s(x'),C(x'+y'+\log\nu))\Big].
 \end{split}                                                       \tag{24}
\]
The error in (13) is smaller than required.

Average on \(I_+\) and \(I_-\) and subtract again.
Since \(j\) is odd, \(\tau_2\) is continuous there;
the jump of \(\tau_1\) is \(\mu(j)/\sqrt j\).
Its modulus is \(\gg N^{-2\lambda}\) by squarefreeness.
By (21) and (24), \(|R_1|\lesssim N^{-3\lambda}\).
Now use coarse goodness at \(x,y\) and (12) to
replace \(x',y'\) by \(x,y\), giving (23).
Neither an unweighted sign hypothesis nor an assumption
about simultaneous large values of Möbius sums was used.

## 5. Contradiction and size of the peaks

Apply (9) to the image of \(J\) under \(s\).
There is a coarse good \(y\in J\) with
\[
         |B(s(y))|\gg_\lambda L,\qquad
           |B^*(s(y))|\le5|B(s(y))|.
\]
Indeed the interior point supplied by (9) may be
moved by at most \(N^{-\lambda/2}\) to ensure coarse
goodness by (22), with negligible cost by (8).
Uniformly for \(x\in J\), \(C(x+y)\gg L\),
because its log coefficient is at least
\((1+2/3+u-4\lambda)/2-127/256+o(1)>0\).
Hence
\[
         |\mathcal B_1(s(y),C(x+y))|\gg_\lambda L^2 .
\]
Relation (23) at \(x=y\) shows
\(|A(y)|\lesssim N^{-\lambda/8}\).
Repeating (23) with arbitrary coarse good \(x\in J\)
gives \(|A(x)|\lesssim N^{-\lambda/8}\), using the
subpower upper bound for the other factor.
This contradicts (9) on the image under \(t\):
the coarse bad set has negligible integral by (22)
and \(\sup_{x\in J}|A(x)|\lesssim1\).
This proves the asserted number of denominators in (20).

Keep at least half of them using the same interval
\(I=I_+\) or \(I_-\). For each reduced \(l/P\)
and \(|\delta|\le N^{-1-28\lambda}\), [F], (4)–(6),
on both parity translates gives
\[
 \sum_{\substack{n\in I\\2\mid n}} M(n)e(n(l/P+\delta))
        =\tfrac12\sum_{n\in I}H(P,n)e(n\delta)
                      +O_\epsilon(N^{3/2+\epsilon}).
\]
Indeed \(P,2P\le N^{1/6}\) and the displacements
are within both windows. By (4) the change in the
sum on the right from \(\delta=0\) is
\(\lesssim N^{\rho-48\lambda}\). Thus the interval
transform has magnitude \(\gg N^{\rho-26\lambda}\)
on a union of disjoint intervals of measure
\[
               \gg N^{-7/8-78\lambda}.                           \tag{25}
\]
Here \(\varphi(P)\gg P\ge N^{u-5\lambda}\),
and disjointness follows by rational spacing.

The interval transform is the convolution of
\(\widehat M\) with the Dirichlet kernel of \(I\)
of \(L^1\) norm \(O(L)\). Given \(\eta\) in (2),
take \(\lambda\) small enough that
\(\rho-26\lambda>3/2+\eta\). The part
\(|\widehat M|\le N^{3/2+\eta}\) is negligible
in the convolution on (25), by the same norm.
Young's inequality now gives the supremum lower
power and a lower bound for the integral in (2)
of
\[
         \gg_p L^{-p} N^{p(\rho-26\lambda)-7/8-78\lambda}.
\]
Let \(\lambda\) be arbitrarily small to obtain (2).

For (3), [V], Theorem 2, applies at every
\(p\ge256/65>134/35\). Since
\(E_M(p)-E_V(p)=(p-4)d/2\), the norm triangle
inequality and its reverse suffice except at equality.
There, restrict to (2) with
\(35/1536<\eta<65/1024\).
On that set \(\sup|\widehat V|\lesssim N^{\rho_V}\)
is negligible compared to \(|\widehat M|\).
This proves (3), also at four.

## 6. Inputs and distinctions

* [D] denotes the external primitive Dirichlet critical-line
  theorem, including conductor one, in OpenAI family 384,
  commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  We use this input, without claiming a rebuild.
* [F] Note 72, SHA-256
  05427dd1be7090bb0f5b0083afe145f5078476ca35ea07067d95537dc6d289f9,
  gives the one-term comparison and upper powers.
  [P] Note 73, SHA-256
  ce97619d38166291356ca28aef0c2a300b0183cf0cbe47230e4439b8092a5258,
  treats \(X_{00}\). [V] Note 74, SHA-256
  3139944f0bfa006a7e059ed9b6222bea4bce678a5c52b733d6493829e24a5654,
  treats \(V\), not the mixed lower power in (2).
* [S] Note 64r1, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  and [T] Note 70, SHA-256
  9a15b1be4d1d872eeaa2e2f57723b278844aa3aad16936c93e9506a24e493b7e,
  give the squared inputs.
* The weighted Möbius signal and its reciprocal-zeta
  transform are classical; compare A. Akbary, N. Ng
  and M. Shahabi, arXiv:1306.1657, Corollary 1.6
  and Section 4. Here (6)–(10) use no negative
  derivative moment hypothesis. For different ordinary
  Goldbach Fourier estimates see A. D. Droll, Hexagon
  2611.01394v1, Lemma 3.2, and T. Zhou, L. Zou,
  K. Yang, X. Miao and T. Yang, Hexagon 2612.01454v1,
  Theorem 1.1.

The argument isolates the high Fourier values of the
original mixed integral. It is not a solution of the
signed residual estimate at every even target.

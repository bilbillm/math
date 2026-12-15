# Sharp clipping thresholds in the separated B22 residual

**Research note 60.** 15 December 2026 UTC. AI-assisted paper
draft. We give two pointwise deletions in the original separated
deep sums. After marking, one can simultaneously cap the absolute
product of the two short weights at a power just above \(0.68986794\)
of the logarithm, and each short weight at a power just above
\(0.57023508\). The deletion uses a small-prime envelope so as to
preserve the comparison of the two deep sums with the prime equation.
Both critical powers are sharp for the absolute mass on that equation:
on lowering either one, both signs separately already cost more than
the target, for almost all targets. This leaves a signed problem.

## 1. The original sums and the deletion rule

Let \(n\) be a large even integer. All logs are natural unless
specified. Write
\[
 L=\log n,\qquad Q=\lfloor n^{1/3}\rfloor,\qquad
 U=\lfloor n^{1/16}\rfloor,\qquad
 M_D(m)=\sum_{\substack{d\mid m\\d\le D}}\mu(d),\qquad
 \alpha(a)=-M_U(a).
\]
Use the original separated gate
\[
 n^{1/4}<a,b\le Q,\qquad |\log(b/a)|>(1+L)^{3/50}.              \tag{1}
\]
For the label pair \((a,b)\) the physical and deep quantities are
\[
 \begin{split}
 P_{a,b}&=\sum_{\substack{ap+bl=n\\ p,l>U\ {\rm prime}}}
                     \log p\log l,\\
 D^R_{a,b}&=\int_{\mathbb T\setminus\mathcal W_n}
              F_a^R(\theta) F_b^R(\theta)e(-n\theta)\,d\theta,\\
 F_a^R(\theta)&=\sum_{U<i\le n/a}R(a,i)e(ai\theta),\\
 R(a,i)&=\Lambda(i)\quad\text{or}\quad
     V(a,i)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(i),\qquad
 d_a=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\right\rfloor .
 \end{split}                                                     \tag{2}
\]
Here \(*\) is Dirichlet convolution with the indicated strict
truncations, \(e(t)=\exp(2\pi i t)\), and \(\mathcal W_n\)
is the union about all reduced fractions of denominator
\(q\le Q\) of the arcs of radius
\(256Q\lfloor\log_2(n+2)\rfloor^2/(qn)\). Use probability
measure on the circle. In particular the zero offset has not
been discarded. For \(X=P,D^\Lambda,D^V\) set
\[
           X[E]=\sum_{(1),\,E}\alpha(a)\alpha(b)X_{a,b}.
\]
The notation \(X[{\rm all}]\) has no additional label test.
For physical masses \(T_\pm[E]\), use \(P_{a,b}\) and replace
the product by \((\pm\alpha(a)\alpha(b))_+\), where
\(x_+=\max(x,0)\).

Use the full marking of Note 53. Fix \(0<\varepsilon<1\)
and a positive integer \(k\). Put
\[
 J_0=\left\lfloor(1/2-\varepsilon/4)\log_2 L\right\rfloor,
 \qquad W=2^{J_0}L^{\varepsilon/8},\qquad Z=e^W .
\]
A label occupies band \(0\le j<J_0\) if some prime divisor
\(p\nmid n\) of that label satisfies
\(2^j L^{\varepsilon/8}<\log p\le 2^{j+1}L^{\varepsilon/8}\).
It is marked if it occupies \(2k\) bands with pairwise index
differences at least three in absolute value. Write \(\mathcal U\)
for the condition that **both** labels are unmarked.

For the next cut take
\[
 \log Y=L\frac{\sqrt{\log\log L}}{\log L},\qquad
 a_*=\prod_{p\le Y}p^{v_p(a)},\quad
 E(a)=2^{\lfloor L/(3\log Y)\rfloor}\sup_{D>0}|M_D(a_*)| .       \tag{3}
\]
The prefactor is \(L^{o(1)}\). By expanding the divisors of
\(a/a_*\), there is the exact inequality
\[
                         |\alpha(a)|\le E(a)
                 \qquad (a\le Q).                               \tag{4}
\]
Use the same definitions on the right. Put
\[
 \begin{split}
 C_s&=\frac{\Gamma(1+s)}{\Gamma(1+s/2)^2},\qquad
 \Psi(s)=\tfrac12(C_s-s+1),\qquad x_s=\Psi'(s),\\
 \lambda&=1/\log2,\qquad \delta=1-\lambda+\lambda\log\lambda,
           \qquad d=(1-\delta)/2,\\
 G_j(s)&=j\Psi(s)+(2-j)d-j(s-1)x_s\qquad (j=1,2).
 \end{split}                                                     \tag{5}
\]
For \(j=1,2\) let \(s_j\) be the unique zero of \(G_j\)
above \(14/5\), and \(\gamma_j=jx_{s_j}\). Thus
\[
 \begin{array}{c|cc}
 j &s_j\ {\rm (approx.)}&\gamma_j\ {\rm (approx.)}\\ \hline
 1&3.21059218&0.57023508\\
 2&2.83109806&0.68986794
 \end{array}                                                     \tag{6}
\]
The indices denote one label and the product, respectively.

**Theorem 1 (pointwise clipping).** For every fixed \(\eta>0\)
one may fix \(\varepsilon>0\) sufficiently small and then
choose a fixed \(k\) from Note 53 so that, with
\[
 \mathcal C=\mathcal U\ \cap\
  \{ E(a),E(b)\le L^{\gamma_1+\eta},\
                       E(a)E(b)\le L^{\gamma_2+\eta}\},
\]
one has, for some \(c>0\), at **every** sufficiently large even \(n\),
\[
 X[{\rm all}]=X[\mathcal C]+O(nL^{-c})
               \qquad (X=P,D^\Lambda,D^V).                      \tag{7}
\]
For either deep sum,
\(D^R[\mathcal C]-P[\mathcal C]\ll_A nL^{-A}\)
for every fixed \(A>0\). Thus the \(o(n)\) problem on the
full gate is equivalent to that on the clipped gate.
One cannot replace the profile test by an arbitrary function of
the two full labels in the comparison argument.

**Theorem 2 (physical sharpness).** For each fixed \(\eta>0\),
for any fixed marking parameters and every fixed \(J>0\),
outside \(O_J(N(\log N)^{-J})\) targets in \(N\le n\le2N\),
both signs satisfy, for some \(c>0\),
\[
 \begin{split}
 T_\pm[\mathcal U,\ |\alpha(a)|>L^{\gamma_1-\eta}]&\gg nL^c,\\
 T_\pm[\mathcal U,\ |\alpha(a)\alpha(b)|>L^{\gamma_2-\eta}]
                                                        &\gg nL^c .
 \end{split}                                                     \tag{8}
\]
One may restrict these lower bounds to labels having no prime
factor at most \(\exp(\sqrt L)\), and even to \((a,b)=1\).
Here and below constants may depend on all the fixed parameters.
These are estimates on actual prime pairs. They are not lower
bounds on the signed sum, and do not rule out stronger clipping
by a cancellation argument. We make no endpoint claim at
\(\eta=0\).

## 2. The tail powers

Here is a more precise version giving both theorems.
For \(j=1\) set \(A_1=|\alpha(a)|,\ E_1=E(a)\);
for \(j=2\) set \(A_2=|\alpha(a)\alpha(b)|,\ E_2=E(a)E(b)\).
Use the cells
\(\nu=(a_*,b_*,(a,b))\), with parentheses denoting gcd.
An additional gate \(\mathcal B\) can restrict
\(a,b,\log(b/a)\) to one interval each with any endpoint
conventions. Write \(X_\nu(\mathcal B)\) for \(X\) on the cell
with that gate, still subject to (1).

**Theorem 3.** Fix \(s\ge14/5\), \(j=1\) or 2, and put
\(\gamma=jx_s\). For each \(\xi>0\), all sufficiently small
fixed \(\varepsilon>0\) and any fixed \(k\), we have
\[
 \sum_{\nu:\,\mathcal U,\ E_j>L^\gamma}
   \left(T_{+,\nu}+T_{-,\nu}+
          \sum_{R=\Lambda,V}\sup_{\mathcal B}|D^R_\nu(\mathcal B)|\right)
             \ll n L^{G_j(s)+\xi}.                              \tag{9}
\]
Here \(T_{\pm,\nu}\) use no additional gate. Conversely for
any fixed marking parameters, and outside an exceptional set
as in Theorem 2,
\[
      T_\pm[\mathcal U,\ A_j>L^\gamma]
                               \gg n L^{G_j(s)-\xi}               \tag{10}
\]
even on the restricted labels of (8). The parameter \(\xi\)
can be arbitrarily small; on the upper side the marking
parameters must be chosen accordingly.

To check the critical parameters, \(C_s\) is the circle mean
of \(|1-e^{iu}|^s\), and \(C_s''>0\). Thus \(x_s\)
is strictly increasing, tends to infinity, and
\(G_j'(s)=-j(s-1)\Psi''(s)<0\). On this range
\[
        2\Psi(s)=C_s-s+1>\max(1,2^{s/2}-s/2).                   \tag{11}
\]
Indeed the crossing result of Note 58, Section 1, and the
strict inequality at \(14/5\) suffice. For reproducibility,
\(3.04226<C_{14/5}<3.04228\), \(G_2(14/5)>0.058\).
The zeros lie in \((3.21059217,3.21059218)\) for \(j=1\)
and \((2.83109805,2.83109806)\) for \(j=2\). These checks
can use \(C_3=32/(3\pi)\) and, for \(|z|\le1/4\),
\[
 \log\frac{C_{3+z}}{C_3}=(2\log2-5/6)z+
 \sum_{r\ge2}\frac{(-z)^r}{r}
                        \sum_{m\ge4}\frac{(-1)^m}{m^r}.
\]
This follows from logarithmic differentiation of the gamma
ratio and its Taylor expansion at 3. For instance keep through
\(r=14\); bound the remaining coefficients by \(4^{-r}\)
also after removing the \(1/r\) to differentiate. In each
alternating sum use 48 terms of Euler's transformation, with
error at most \(2^{-48}4^{-r}\) by the Laplace integral for
\(m^{-r}\).

For (7), apply Note 53, Corollary 2, to the union of the marked
cells, with the two separated components treated individually.
Its physical counterpart follows by the profile comparison in
that note. The marked estimate is used **before** imposing the
new envelope tests. In (9) take for each \(j\) an \(s>s_j\)
so close that \(jx_s<\gamma_j+\eta\), and then take \(\xi\)
small compared with \(-G_j(s)\). Use both orientations for
\(j=1\); the positive sums in (9) can cover overlaps.
Finally apply Note 53, Theorem 1, to \(\mathcal C\): for
every fixed \(A\), (3) uses only primes within the cutoff
in its equation (2), and the marking bands are contained
there as well. This proves (7) given Theorem 3. To obtain
(8) take \(s<s_j\) sufficiently close and use (10).

## 3. A maximal rough moment

The necessary one-label **upper** estimate is a rescaled
version of Note 59. Its prime density condition cannot simply
be applied to a weight vanishing up to a moving cutoff.
We give the rescaling details.

Let \(L\) be a large real parameter, \(L^{1/3}\le W\le
2\sqrt L\), \(R_0=L/W\), and \(P^-(m)\) the least prime
factor with \(P^-(1)=\infty\). For \(m\le e^L\) set
\[
 H(m)=\sup_{u\in\mathbb R,\ 0\le v\le 2R_0}
        \left|\sum_{\substack{d\mid m\\
                        u<(\log d)/W\le u+v}}\mu(d)\right|.
\]
This dominates the supremum of all prefixes, including the
full sum. For fixed \(s>2\) put \(t=s/2,\ \rho=2^t\) and
\(M=\max(1,\rho-t,C_s-s+1)\). Then
\[
        \sum_{\substack{m\le e^L\\ P^-(m)>e^W}}
                   \frac{H(m)^s}{m}\ll R_0^{M+o(1)}.             \tag{12}
\]
The proof also works for the supremum of any one of these
prefixes with open or closed endpoints.

First reduce to squarefree \(m\); \(H\) depends only on its
radical and the extra factor on each list is at most
\(\prod_{e^W<p\le e^L,\ p\mid m}(1-1/p)^{-1}\ll1\) since
\(\omega(m)\le L/W\). Use prime coordinates
\(u_p=(\log p)/W>1\), masses \(w_p=1/p\), and all squarefree
lists on \(1<u_p\le v\), \(1\le v\le R_0\), as in the
harmonic proof of Note 59, Sections 2–4. Here are the
inputs for that proof in these coordinates.

* The sum of the masses is \(\log v+O(1)\);
  \(\sum w_p u_p\ll v\). The inflation on a list \(m\)
  is now \(m^{1/(Wv)}\), changing the masses by a total
  \(O(1)\). On a block \(v<u_p\le2v\), the mass of a cell
  of length \(\ell=\min(h,1)\) is \(O(\ell/v)\) for all
  \(R_0^{-B}\le h\le R_0\), with \(B\) any fixed number.
  Indeed when \(W\ell\le1\), Brun–Titchmarsh at physical
  length \(\asymp e^{Wu}W\ell\) starting at \(e^{Wu}\)
  gives this since \(Wu\ge W\gg_B\log R_0\). For \(W\ell>1\)
  cover by \(O(W\ell)\) intervals of unit physical log width.
* For a band \(\xi=\beta x,\ 1\le x\le3/2\), take high
  primes on \(A<u_p\le v\), where
  \(A=\max(1/\beta,C(1+\log(1+\beta))^4)\), \(C\) large.
  In the one- and two-point estimates (8) of Note 59
  replace the prime sum by integration against \(du/u\).
  The local functions are products of bounded fixed powers
  at least one of \(1-\cos(\beta xu)\), with derivatives
  \(O_s(\beta)\). By partial summation and the classical
  prime number theorem the error on \([a,2a]\) is
  \(O_s((1+\beta)(1+Wa)^2 e^{-c\sqrt{Wa}})\), summable
  from \(A\) on uniformly. Thus the estimates hold with
  the same \(v/A\), phase \(-1\) and density one. In
  particular with the independent odds \(\rho/p\), writing
  \(Z(x)=\prod_{p\mid m}(1-\cos(\beta x u_p))\) and
  \(d_b=\rho(\operatorname{mean}(1-\cos u)^b-1)\) with
  circle mean, we have for \(A<v\)
  \[
    \begin{split}
       \mathbb E Z(x)^b&\asymp(v/A)^{d_b},\\
       \mathbb E Z(x)^b Z(x')&\ll(v/A)^{d_b}
         \max(1,\min(v/A,1/(\beta A|x-x'|)))^{d_{b+1}-d_b}.
    \end{split}
  \]
  These are unchanged up to constants by the stated inflation.
  The low primes through \(1/\beta\) cost a bounded factor
  since \(|1-1|^s=0\); intermediate primes cost a power
  of \(1+\log(1+\beta)\).
* For clarity let \(F(x)=\sum_{d\mid m}\mu(d)
  \psi((x-(\log d)/W)/h)\), \(\psi\) smooth compactly
  supported. With \(h_0=\max(h,1)\), the band calculation
  (9) and the energy estimate (7) in Note 59 now give
  \[
       \sum_m w(m)(\|F\|_2+h\|F'\|_2)^s
         \ll (\log R_0)^C h^t(v/h_0)^{M+t}
           \qquad(h_0\le v\le R_0),                             \tag{13}
  \]
  also with the inflation. Here \(w(m)=1/m\) on these
  squarefree lists, with no constraint on the total product.
  The band argument uses only the two estimates just displayed,
  the mass bounds for \(\sum w_pu_p\) and the fixed cosine
  shape. The interval containing the support of \(F\) has
  length \(O(h+(\log m)/W)\); adjoining a prime translates
  by \(u_p\). Thus in (11)–(14) of that note the support
  factor is \(1+(\log m)/(Wv)\); the initial inflation for
  \(h\ge1\) is \(m^{1/(Wh)}\) up to \(u_p\le C_1 h\).
  All other parts of the supremum argument use just (13),
  the block cell mass bound and the product of
  \(1+2^{s/k'}/p\) for a large auxiliary integer \(k'\),
  unrelated to the marking threshold. For example the mixed
  term summed over a block costs
  \[
        \delta' S(v')+
        (C/\delta')^{Ck'}(\log R_0)^C(v/h_0)^{M+s/k'},
  \]
  where \(v'=\min(2v,R_0)\) and
  \(S(v')=h^{-s/k'}\sum_m w(m)(\int |F|^{k'})^{s/k'}\)
  up to that size. This gives \(R_0^{o(1)}(R_0/h_0)^M\)
  for the weighted \(s\)-power of the position supremum.
* Telescope both endpoints as there to width
  \(h_*\asymp R_0^{-B}\). The final possible close pair
  now has log distance \(O(W R_0^{-B})\) in the original
  variables. The last estimate of Note 59, Section 4,
  with all variables at most \(e^L\) and ordinary divisor
  majorants, costs at most \(O_s(W R_0^{-B}L^{K_s})\)
  for such pairs including the remaining list, where the
  constant exponent \(K_s\) is independent of \(B\).
  Since \(R_0\ge\sqrt L/2\), take \(B\) sufficiently large.
  Isolated endpoints cost \(O(R_0)\).

This proves (12). On a dyad \(A_0\le m<2A_0\) with
\(2A_0\le e^L,\ \log A_0\gg L\), we also have
\[
 \sum_{\substack{m\ {\rm in\ dyad}\\P^-(m)>e^W}}
                          H(m)^s\ll (A_0/L)R_0^{M+o(1)}.         \tag{14}
\]
Insert \(\log m\), split over exact prime powers \(p^a\),
use \(H(m)\le 2H(m/p^a)\), and sum
\(\sum_{p^a\le x}\log(p^a)\ll x\) before using (12).

## 4. Deleting whole cells

We prove (9). By Note 53, Theorem 1, the sum of the comparisons
costs \(O_A(nL^{-A})\) for any fixed \(A\), on any union of
the cells used here. The two components in (1) cost a factor
of at most two. In bounding the nonnegative physical part we
can drop any additional cuts. On a pair of gcd \(g\) we have
\[
           P_{a,b}\ll n L^{o(1)}\frac{g}{ab}{\bf1}_{g\mid n}.
                                                                    \tag{15}
\]
This is the two-residue sieve of Note 55, Section 2:
divide the equation by \(g\), then the progression has
length at most \(ng/(ab)+1\), with \(ng/(ab)\ge n^{1/3}\).
Outside primes dividing \(2nab\) there are two forbidden
residues and otherwise at least one. The local loss is
\(O(\prod_{p\mid 2nab}(1+C/p))=L^{o(1)}\), and the same
level and sieve range as there apply since \(p,l>U\).

For a positive integer \(g\) define
\[
 B_s(g)=\sum_{\substack{a\le Q,\ g\mid a\\ a\ {\rm unmarked}}}
                         \frac{E(a)^s}{a}.
\]
For \(s\ge14/5\),
\[
 B_s(g)\ll\frac{2^{s\omega(g)}}{g}
              L^{\Psi(s)+O_s(\varepsilon)+o(1)}.                 \tag{16}
\]
In fact unmarking passes to divisors, and
\(E(gu)\le2^{\omega(g)}E(u)\) by adding just the missing
prime factors in the radical. For \(g=1\) write \(a=rmv\),
with primes respectively at most \(Z\),
in \((Z,Y]\), and above \(Y\). Then
\(E(a)\le L^{o(1)}2^{\omega(r)}H(m)\). The reciprocal
sum over \(v\) is \(L^{o(1)}\) by Mertens. The unmarked
part \(r\) uses primes of log size at most \(L^{\varepsilon/8}\),
primes dividing \(n\), and primes in \(O_k(1)\) bands:
select greedily among its occupied indices. Each band has
bounded prime reciprocal mass; there are at most
\((1+\log L)^{O_k(1)}\) choices. Thus
\[
 \sum_r 2^{s\omega(r)}/r
                   \ll L^{2^s\varepsilon/8+o(1)}
\]
on this support, using \(\sum_{p\mid n}1/p=O(\log\log L)\).
For \(m\) use (12) with \(R_0\asymp L^{1/2+\varepsilon/8}\),
and (11). This proves (16).

For the other side when \(j=1\) it is important **not** to
replace the untested weight by its maximal envelope.
For \(g\le G=\exp((\log L)^3)\), Note 50, (8), with its
unrestricted least-prime slot and summed over the dyads gives
\[
 B_{\rm abs}(g)=
 \sum_{\substack{n^{1/4}<b\le Q,\ g\mid b\\ b\ {\rm unmarked}}}
       \frac{|\alpha(b)|}{b}
          \ll\frac{\tau(g)}g L^{d+O(\varepsilon)+o(1)}.          \tag{17}
\]
Here \(\tau\) counts divisors. For larger \(g\) use the
trivial \(O(\tau(g)L^2/g)\). For any fixed \(H_0>0\),
\[
 \sum_{g\mid n}\tau(g)^{H_0}/g\le L^{o(1)},\qquad
 \sum_{\substack{g\mid n\\g>G}}\tau(g)^{H_0}/g
                             \ll_A L^{-A}
\]
for any fixed \(A\), by the divisor Euler product and
Rankin's trick with exponent \(1/\log L\) as in Note 52, (16).

Apply (4) on the tested labels and insert
\(L^{-(s-1)\gamma} E_j^{s-1}\) on the indicated tail.
In (15) group by the exact gcd and then relax to divisibility.
The physical bound for \(j=2\) is
\[
      \ll n L^{-(s-1)\gamma+o(1)}
                         \sum_{g\mid n}g B_s(g)^2 .
\]
For \(j=1\) replace one \(B_s(g)\) by \(B_{\rm abs}(g)\).
Equations (16)–(17) give (9) by taking \(\varepsilon\) small
enough in terms of \(s,\xi\), and taking the comparison
saving \(A\) sufficiently large.

## 5. Large sharp values of either sign on rough dyads

For this section put \(L_0=\log(2N)\),
\(W_0=\sqrt{L_0}\), \(R_0=L_0/W_0\). Take
\[
 N^{.255}\le A_0\le N^{.32},\qquad
        \log D=\tfrac1{16}\log N+O(1).
\]
In the next two displays sum over
\(A_0\le a<2A_0,\ P^-(a)>\exp W_0\). Write
\(B_D(a)=-M_D(a)\). For either sign and every fixed
\(s>14/5\),
\[
           \sum_a (\pm B_D(a))_+^s
                   = A_0 L_0^{\Psi(s)-1+o(1)}.                 \tag{18}
\]
The lower bound holds even on squarefree labels. Equation (14)
and (11) give the upper bound. We give the rough lower bound
because removing all primes through \(\exp W_0\) changes the power.

Fix a sufficiently small constant \(c_0>0\), say below \(10^{-4}\),
to be decreased in terms of \(s\). On squarefree \(g>1\) put
\(b_g(u)=M_{\exp u}(g)\); its support is contained in
\([0,\log g]\). Consider \(g\) with primes on
\(W_0<\log p\le c_1 L_0\), with
\(\log g\le c_0 L_0\), \(\omega(g)\le C\log L_0\),
where \(0<c_1<c_0\) is sufficiently small and \(C\)
sufficiently large. We claim
\[
              \sum_g\frac1g\int_{\mathbb R}|b_g(u)|^sdu
                            \gg L_0 R_0^{C_s-s+1}.              \tag{19}
\]
Indeed by Hölder on the support and Plancherel on
frequencies \(x/W_0\), \(1\le x\le 3/2\),
\[
 \int |b_g|^s
  \gg L_0^{1-t}W_0^t
         \left(\int_1^{3/2}
            \prod_{p\mid g}|1-\exp(ix\log p/W_0)|^2 dx\right)^t .
\]
The factor \(W_0\) in the squared norm uses the Fourier
transform of the step, with denominator frequency and numerator
the divisor product. Partition the band into \(\asymp R_0\)
intervals \(I\) of length \(\asymp1/R_0\).
For each,
\[
 \sum_g \frac1g
      \prod_{p\mid g}\inf_{x\in I}|1-\exp(ix\log p/W_0)|^s
                                          \gg R_0^{C_s}.         \tag{20}
\]
Before the size and count restrictions and including the empty
list the sum is an Euler product. Taking infima rather than
a fixed value in \(I\) changes its log by \(O(1)\), since the
local loss is \(O_s(\log p/L_0)\) before multiplication by
\(1/p\). At a fixed frequency the prime number theorem as in
Section 3 and integration of a bounded periodic function with
mean \(C_s\) give log equal to \(C_s\log R_0+O_{s,c_1}(1)\).
Under the normalized product the expected log product is
\(O_s(c_1 L_0)\), and expected prime count \(O_s(\log L_0)\).
Markov retains at least half the mass with the indicated choices;
removing 1 is harmless. This proves (20). Superadditivity of
the \(t\)-power gives the factor \(R_0^{1-t}\) on summing
the intervals, hence
\(L_0^{1-t}W_0^tR_0^{1-t+C_s}=L_0R_0^{C_s-s+1}\),
as claimed.

Adjoin a prime \(r\) with \(2c_0 L_0<\log r<3c_0 L_0\),
of total reciprocal mass bounded below by a constant, and put
\(g'=gr\). Then
\(b_{g'}(u)=b_g(u)-b_g(u-\log r)\) has disjoint pieces,
so either sign of \(b_{g'}\) has \(s\)-power integral equal
to the integral in (19). Use labels
\[
      a=g'qv,\qquad D/g'<q\le D,\qquad
                A_0/(g'q)\le v<2A_0/(g'q)
\]
with \(q,v\) prime. They are rough as required and
\(v>D\ge q>r\), with all primes of \(g\) smaller than \(r\).
The representation is unique. Since \(1<g'<D\),
\(B_D(a)=b_{g'}(\log(D/q))\). The number of \(v\)'s
is \(\gg A_0/(g'qL_0)\). In the remaining \(q\)-sum,
partial summation with the prime number theorem gives
\[
 \sum_{D/g'<q\le D\ {\rm prime}}
       \frac{(\pm b_{g'}(\log(D/q)))_+^s}{q}
 \ \ge\ \frac{c}{L_0}\int |b_g(u)|^sdu
                      -O(L_0^{C'}e^{-c\sqrt{L_0}}).
\]
Here the reciprocal prime integral transforms to
\(du/(\log D-u)\); the number of steps and total variation
are polynomial in \(L_0\) by the count restriction.
The sum of \(1/g'\) costs at most a power of \(L_0\).
Equation (19) therefore gives the claimed lower bound in (18).

Fix \(\zeta>0\) sufficiently small. For either sign, the set
\[
 L_0^{x_s-\zeta}\le \pm B_D(a)\le L_0^{x_s+\zeta}               \tag{21}
\]
contains at least
\[
               A_0 L_0^{\Psi(s)-1-s(x_s+\zeta)-o(1)}            \tag{22}
\]
such rough labels. To see this, use the upper moments at
\(s+u\) and \(s-u\) on the two tails in (18).
The loss relative to (18) is a fixed power of \(L_0\)
by differentiability of \(\Psi\) when \(u>0\) is sufficiently
small. Divide the remaining moment by \(L_0^{s(x_s+\zeta)}\).
For an untested label we use instead Note 49, Corollary 2:
either exact sign \(B_D(a)=\pm1\) occurs on at least
\(A_0 L_0^{d-1-o(1)}\) such labels. Its size conditions hold
because \(2\log D\le(.125+o(1))L_0\) while
\(\log A_0\ge(.255-o(1))L_0\).

All these sets may be made stable on
\(D\le U\le D\exp(L_0^{-B})\), for \(B\) sufficiently large
in terms of the fixed exponents. Indeed remove labels
having a divisor in this strip; they number
\(O(A_0(L_0^{-B}+1/D)+D)\) by counting multiples.
The implicit \(o(1)\)'s are uniform in the dyads and \(D\)
in the stated ranges. This stability concerns the exact
values, not just their signs.

## 6. Sharpness on the prime equation

To prove (10) fix \(s\ge14/5\). Choose \(s'>s\) close
enough that \(G_j(s')>G_j(s)-\xi/3\). Use (21)–(22)
at \(s'\), with \(\zeta\) sufficiently small that
\[
 x_{s'}-\zeta>x_s,\qquad j(s'+1)\zeta<\xi/3 .
\]
For \(j=1\) use the exact unit sign on the second side.
For \(j=2\) use (21) on both sides. Prescribe both
individual signs to obtain either desired product sign.
Cover the possible \(\log U\)'s by \(O(L_0^B)\) cells of
width at most \(L_0^{-B}\), using the left endpoint for
\(\log D\). The stability just proved allows the same label
sets for every target of a cell.

Take dyads \([A,2A),[B_0,2B_0)\) with
\[
     N^{.26}\le A\le N^{.27},\qquad
     N^{.30}\le B_0\le N^{.31}.
\]
There are \(\gg L_0^2\) disjoint dyad pairs, all satisfying
(1) throughout the target block. By construction the labels
in our two sets \(\mathcal A,\mathcal B'\) are unmarked:
the highest log endpoint of the bands is at most \(\sqrt L\).
They satisfy the indicated strict amplitude test for all large
\(N\), since \(L/L_0\to1\) uniformly. We use the elementary
prime-pair count of Note 50, Section 6, with \(d=j=1\)
in **its** notation. Its proof needs only the power ranges
of these dyads and coprimality of every label with all moduli
through a sufficiently large fixed log power. Consequently
for each of our frozen choices the prime-log count on the
two sets, even with primes restricted to
\[
       N/(100A)\le p\le 2N/A,\quad
       N/(100B_0)\le l\le 2N/B_0 ,
\]
is at least
\[
            cN\frac{|\mathcal A|}{A}\frac{|\mathcal B'|}{B_0}    \tag{23}
\]
apart from \(O_{J'}(N L_0^{-J'})\) even targets, for any
fixed \(J'>0\). The constant can be absolute; the sets
here have densities bounded below by fixed negative powers
of \(L_0\).

For clarity the minor estimate in that proof, with major
denominators through \(K=\lfloor L_0^H\rfloor\) and radii
\(2K/N\), is \(O(N^3 L_0^8/K)\) for the sum of the squared
minor errors. It uses Cauchy on the long variable, spacing
of the approximating rational and Bessel, unchanged for
arbitrary subsets. On the major intervals Siegel–Walfisz
gives \(\mu(q)/\varphi(q)\) on each side since all labels
are units, with arbitrary log savings after \(H\) is fixed.
The continuous convolution contains the overlap
\(N/4\le x\le3N/4\) on the first side and \(n-x\) on the
second, for each label pair. Its truncation error is
\(O(N/K)\). The series has terms
\(\mu(q)^2 c_q(n)/\varphi(q)^2\) with Ramanujan sum \(c_q\).
Its full product is bounded below on even targets, and its
mean absolute tail is \(O(K^{-1+o(1)})\) by summing
\(\tau(q)/\varphi(q)^2\) over \(q>K\). These estimates prove
(23) by taking \(H\) large in terms of \(J'\) and the
density powers. They use no pointwise prime-pair conjecture.
Take \(J'\) large enough for a union bound over the grids,
dyads and signs. All selected primes exceed \(U\).

Summing (23), including the guaranteed absolute amplitudes,
gives at least
\[
 n L_0^{\,j(\Psi(s')-(s'-1)x_{s'}-(s'+1)\zeta)
                            +(2-j)d-o(1)},
\]
which implies (10). Contributions with \((a,b)>1\) are
negligible: the gcd divides \(n\) and has least prime above
\(\exp W_0\), so (15), \(|\alpha|\le\tau\) and the harmonic
divisor bound cost at most
\[
       n L_0^{O(1)}
       \sum_{\substack{g\mid n,\ g>1\\P^-(g)>\exp W_0}}
                                 \tau(g)^2/g
           \ll n L_0^{O(1)}\exp(-W_0).
\]
For the last inequality use the divisor Euler product over
the at most \(O(L_0)\) eligible prime divisors of \(n\).
This finishes the proof.

## Inputs and distinctions

* skayla2007, [balanced short-factor residual, PR 8794](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794);
  see [the separated split, PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)
  for the two tasks. The marking mechanism is prior work.
* W. Aquila, [Fractional moments of the sharp Möbius divisor
  sum on integers and reflected primes](https://hexagonmath.org/pdf/2611.01098v1),
  especially Section 11.5. The moment estimates in this paper
  use the moving rough cutoff and a maximal prefix on the
  upper side; the lower estimates are on actual pairs with
  two specified large-amplitude tests or one such test.
* Notes 49 and 50, rough unit signs and the pointwise
  unmarked estimates, SHA-256
  fdbc415f6d903547d6124e20bf120306ceaaf0148ccb8735dd1e3b4dfb8f6cdd
  and fd905d8b6565f9ce0f784d940449946ad8185ceadfc6720a9ad6788b5de34c09.
* Notes 52 and 53, gcd and exact-profile comparisons, SHA-256
  329c3eb4673334c686b2afe6c67d334a2c2a10080335ba1f9c6873624d3cfc0d
  and 0c361573ada7d91c076918c7cc2805c65675950439e53456ceb597add253b3ff.
* Note 55, Section 2, prime line sieve, SHA-256
  0111878c67202c8c6f8944c3f35e816b34fffbb005cd612063108eec3ffdce46.
* Notes 58 and 59, higher sharp moments and maximal moments,
  SHA-256
  6f675cc524325d1fc35f822372d6b292cc0c949e74bb445e67bfacd5c16c5e98
  and 79858251a20951e727826bcf56704939690430c004ab0e082132975e805e53a1.

This is an AI-assisted paper argument. It does not bound the
remaining signed clipped correlation by \(o(n)\), and is not a
Lean verification, an official submission or a proof of Goldbach.

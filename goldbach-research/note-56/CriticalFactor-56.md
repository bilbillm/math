# The critical log-log factor for sharp Möbius divisor sums

**Research note 56.** 15 December 2026 UTC. AI-assisted paper
draft. We match Aquila's fractional-moment upper bound at and
above the transition. At the transition the remaining factor is
the inverse square root of the double logarithm, on ordinary
integers, fixed-radical reflected primes and fixed even shifts
of primes in the ranges below. The lower bound uses a signed
four-frequency calculation with two barriers on the same list
of prime factors. At zero drift the barrier probability must
be retained in the fourth moment as well as the second. We
also obtain the order of a harmonic average of powers of the
integrated absolute sharp sum.

## 1. Results and scope

All logs are natural. Write
\[
 M_R(n)=\sum_{\substack{d\mid n\\d\le R}}\mu(d),\quad
 Y=\min(R,X/R),\quad l=\log Y,\quad
 \beta=1/\log 2,\quad s_*=\frac{2\log\beta}{\log 2}.
\]
For fixed \(s_*\le s\le2\) put \(\lambda=2^{s/2}\) and define
\[
 \mathcal B_s(l)=l^{\lambda-1-s/2}\mathcal H_s(l),\qquad
 \mathcal H_s(l)=
   \begin{cases}
    (1+\log l)^{-1/2}&s=s_*,\\
    1&s>s_*.
   \end{cases}                                                 \tag{1}
\]
We use these functions only at arguments larger than one.

**Theorem 1.** As \(Y\to\infty\),
\[
                  \mathbb E |M_R(n)|^s\asymp \mathcal B_s(l)   \tag{2}
\]
in each of these settings.

* Integers \(1\le n\le X\), with no further size restriction.
* \(n=X-p\) for primes \(p<X\), where \(X\) is an even integer
  supported on a fixed finite set of primes and
  \(Y\le X^{1/2-\epsilon}\), for fixed \(0<\epsilon<1/2\).
* \(n=p+d>0\), \(p\le X\) prime, for a fixed nonzero even
  integer \(d\), with \(Y\le X^{1/2-\epsilon}\).

Here averages have denominator \(\lfloor X\rfloor\) or \(\pi(X)\)
as appropriate. Constants may depend on the fixed parameters.
The lower bounds hold on squarefree \(X/2<n<3X/4\) alone, keeping
the original denominator. On ordinary integers and on the prime
rows with \(R=Y\), either \((M_R(n))_+^s\) or \((-M_R(n))_+^s\)
can replace the absolute power in (2). Here \(x_+=\max(x,0)\).
At \(R=X/Y\) on prime rows the corresponding two lower bounds
are for \((\pm\mu(n)M_R(n))_+^s\) on the same squarefree set.
This last qualifier matters: we do not remove that parity factor.

At \(s_*\), \(\lambda-1-s/2=-\delta\) for
\(\delta=1-\beta+\log\beta/\log2\).
Aquila [A, Theorem 1 and Section 7] supplies the upper bounds
in (2), including the critical factor. We use this preprint
input only for that direction. The lower bounds are proved here.
In [A, Section 11] the power of \(l\) for \(s_*\le s\le2\)
was already obtained; the power of \(\log l\) at \(s_*\) was
left open. Below \(s_*\), [A] already gives the two-sided order
\(l^{-\delta}(1+\log l)^{-3/2}\). At \(s=2\), there are prior
results even with constants in substantial ranges. We claim
neither a new power of \(l\) there nor an asymptotic constant in
(2). Ford, Gabdullin and Pratt [F] give the important unsigned
divisor-interval precedent; the critical factor here agrees
with that precedent at half the signed moment order.

Here is a second form useful for sums with many small-prime
profiles. For a squarefree \(g>1\) write
\[
 b_g(u)=\sum_{\substack{d\mid g\\\log d\le u}}\mu(d),
 \qquad J_g=\int_{\mathbb R}|b_g(u)|\,du,
 \qquad b_1=0,\quad J_1=0 .
\]
The convention at one is only for this integrated model.
In particular the support for \(g>1\) is in \([0,\log g]\).
Let \(w(g)=\prod_{p\mid g}w_p\) for
\(w_p\ge0,\ |w_p-1/p|\le C/p^2\). Put \(P_z=\prod_{p\le z}p\).

**Theorem 2.** For the same \(s\), as \(D=\log z\to\infty\),
\[
 \begin{split}
 \sum_{g\mid P_z}w(g)J_g^s&\asymp_{s,C}
                  D^{\lambda+s/2}\mathcal H_s(D),\\
 \sum_{g\mid P_z}w(g)\int_{\mathbb R}|b_g(u)|^sdu
             &\asymp_{s,C}D^{\lambda+1-s/2}\mathcal H_s(D).
 \end{split}                                                    \tag{3}
\]
In the lower bounds we may prescribe \(g\le z^\eta\) for any
fixed \(\eta>0\), with constants now also depending on \(\eta\).
For example, the first sum with \(s=2,\ w(g)=1/\varphi(g)\)
has order \(D^3\), with no iterated-log loss. The lower bounds
can exclude any fixed finite list of primes at constant cost.

The lower-bound transfers of Sections 6 and 7 use Aquila's
marked-prime and two-prime devices [A, Sections 5, 10, 11.4].
The main new step is the estimate on the small prime factors
in Sections 2–4. Instead of a fixed number of broad blocks and
a loss \(l^{o(1)}\), we work simultaneously on all dyadic
log-prime scales. The critical walk is constrained from its
large-prime end; excessive counts at its other end are also
restricted. We give the details since replacing a signed local
product by its absolute value prime by prime would not give
the argument.

## 2. A count event

Let \(\rho=\lambda\log2\); then \(1\le\rho\le2\log2\).
Fix
\[
  \rho<\rho'<\frac{\log2}{\log(3/2)},\qquad
  C_0>2,\qquad a=4.
\]
For independent Poisson variables \(N_1,\ldots,N_J\) of mean
\(\rho\), impose for every \(1\le j\le J\)
\[
 \begin{split}
 j+a\log(1+j)-H\ \le\ \sum_{i=1}^jN_i&\le C_0 j+H,\\
                         \sum_{i=J-j+1}^J N_i&\le \rho' j+H .
 \end{split}                                                    \tag{4}
\]
Write \(G\) for this event, also used for other count lists.
For sufficiently large fixed \(H\) we have
\[
        \Pr(G)\asymp h_J,\qquad h_J=
           \begin{cases}(1+J)^{-1/2}&\rho=1,\\1&\rho>1.\end{cases}       \tag{5}
\]
For \(\rho>1\) this follows by exponential tails and a union
bound. We detail the case \(\rho=1\).

Put \(S_j=\sum_{i\le j}(N_i-1)\), \(S_0=0\). If
\(T=\inf\{j\ge1:S_j=-1\}\), then
\(\Pr(T=j)=j^{-1}\Pr(S_j=-1)\). Indeed a list of these
increments with total \(-1\) has exactly one cyclic start with
nonnegative proper partial sums, immediately after the first
minimum of the partial sums indexed from zero through \(j-1\).
Also \(T<\infty\) almost surely: by conditioning on \(N_1\)
and successively descending one level, \(\Pr(T<\infty)\)
solves \(x=\exp(x-1)\) in \([0,1]\).
Stirling's bounds now give
\[
 \Pr(\min_{i\le j} S_i\ge0)\asymp (1+j)^{-1/2},\qquad
 \Pr(\min_{i\le j} S_i\ge-b)\ll (1+b)(1+j)^{-1/2}                \tag{6}
\]
for integers \(b\ge0\). For the second estimate the hitting
time is a sum of \(b+1\) copies of \(T\); truncate each at
\(j\) and apply Markov.

We also have \(\Pr(\max_{i\le j}S_i\le b)\ll(1+b)/\sqrt{1+j}\).
For \(b=0\), split at the last minimum of the walk through time
\(j\). The reversed initial increments have partial sums at
most zero; the remaining partial sums are strictly positive.
The latter survival probability through length \(m\) is
\(\gg1/\sqrt{1+m}\) by taking a positive first step and using
(6). Summing the disjoint alternatives and using monotonicity
proves the bound at zero. The truncation argument for \(b+1\)
successive strict upper records gives the general case.
Consequently, for \(x\ge0\) integral,
\[
 \Pr(\min_{i\le j}S_i\ge0,\ S_j=x)\ll
                    (1+x)(1+j)^{-3/2}.                         \tag{7}
\]
Indeed split into thirds. The first survives, the reversed last
has maximum at most \(x\), and given both, the middle must hit
one value, of probability \(O((1+j)^{-1/2})\) by Stirling.

Inside flat survival through \(J\), remove failures of the
lower curve in (4). At step \(j\), use (7) and (6) on the
remaining walk. Only \(a\log(1+j)>H\) can contribute, and the
total removed is at most a constant times
\[
  \sum_{\substack{1\le j\le J\\a\log(1+j)>H}}
  \frac{(1+\log(1+j))^3}{(1+j)^{3/2}\sqrt{1+J-j}} .
\]
The part \(j\le J/2\) is arbitrarily small compared with
\(h_J\) on increasing \(H\); the rest is \(o(h_J)\) for
\(J\to\infty\). Upper violations for \(j\le J/2\) cost
\(O(h_J e^{-c(j+H)})\) each: for the first \(j\) steps use
(6) on the rest and a Poisson upper tail with the factor
\(1+(S_j)_+\); for the last \(j\) use independent flat
survival on the initial segment. For larger \(j\), exponential
tails suffice. This proves (5) using (6) also for the upper
bound.

## 3. A band carrying square mass

For now take \(D=M2^J\), with \(M\) a sufficiently large fixed
constant, and use only primes whose log lies in
\[
      I_j=(R_j,2R_j],\qquad R_j=D2^{-j},\qquad 1\le j\le J .
\]
Include primes independently in \(g\), with odds \(\lambda w_p\);
denote the resulting probability by \(\mathbb P\). The product
normalizer is \(\asymp_{M,s,C}D^\lambda\) by Mertens.
Apply \(G\) to the bin counts in this order. On \(G\), for
large \(J\),
\[
   k=\omega(g)\ge2,\qquad k\ll J,\qquad \log g\ll D .             \tag{8}
\]
The last bound follows by summing \(2R_j(C_0j+H)\).
Let \(B_g=2^{-k/2}b_g\). For the Fourier transform with kernel
\(\exp(-itu)\), and \(g>1\),
\[
 it\widehat B_g(t)=2^{-k/2}\prod_{p\mid g}(1-p^{-it}).
                                                                    \tag{9}
\]
Choose a real Schwartz function \(\psi\) whose transform is
smooth, nonzero and supported where \(1\le |t|\le5/4\).
Write \(F_g=\psi*B_g\).

For \(j\) as above, the prime number theorem with classical
remainder and partial summation give
\[
 \sum_{\log p\in I_j}\frac{e^{it\log p}}p=
    \int_{R_j}^{2R_j}e^{itx}\frac{dx}{x}
            +O((1+|t|)e^{-c\sqrt{R_j}}).                          \tag{10}
\]
This also holds for subintervals. The integral is
\(O(\min(1,1/(R_j|t|)))\), allowing the trivial bound at zero.
Fixed \(O_C(p^{-2})\) perturbations give summable errors.

We claim
\[
 \mathbb P(G)\asymp h_J,\qquad
 \mathbb E\,{\bf1}_G|\widehat B_g(t)|^2\asymp h_J
                      \quad(1\le |t|\le5/4).                     \tag{11}
\]
Indeed bias the law by \(\prod_{p\mid g}Z_p(t)\), where
\(Z_p(t)=1-\cos(t\log p)\). Its expectation is \(\asymp1\)
on the band by (10). In either the original or biased law the
odds \(a_p\) have sum \(\rho+O_C(1/R_j)\) in bin \(j\) and
maximum \(O_C(e^{-R_j})\). The probability of any count
list in \(G\) is within constant factors of its probability
for the Poisson list of Section 2. In fact, in the coefficient
of degree \(m\) of \(\prod_{I_j}(1+a_p x)\), the ratio to
\((\sum a_p)^m/m!\) is the probability of distinct draws with
replacement from the normalized odds, between
\(1-O_C(m^2e^{-R_j})\) and one. The reverse constraint gives
\(m\le\rho'(J-j+1)+H\). Since \(R_j=M2^{J-j}\), the errors,
the log costs \(O_C(m/R_j)\) in replacing the means, and the
errors in the normalizers are summable, with the collision
probabilities bounded away from zero on choosing \(M\) large.
Now (5) and (9) prove (11). The empty product in the bias is
harmless since \(G\) excludes \(g=1\).

## 4. Four frequencies with both count restrictions

We prove
\[
              \mathbb E\,{\bf1}_G\|F_g\|_4^4\ll h_J/D .          \tag{12}
\]
The implied constant can depend on \(H,M\). In the integral
for the fourth power the four frequencies on the band sum to
zero. Only two positive and two negative are possible. Take
\(t_1,t_2>0,\ t_3,t_4<0\), up to permutation, and put
\[
 \begin{split}
 u=t_1+t_3,\quad v=t_1+t_4,\quad y=\max(|u|,|v|),\quad
 z'=\min(|u|,|v|),\\
 A=\min(D,1/y),\qquad B=\min(D,1/z').
 \end{split}
\]
Use \(1/0=+\infty\); thus \(1\le A\le B\le D\).
All Fourier factors except for the prime products in (9)
are bounded on a set of bounded volume. The local product is
real:
\[
 X_p=\frac14\prod_{i=1}^4(1-p^{-it_i})
 =\frac12\left(1+\sum_{i=2}^4\cos((t_1+t_i)\log p)
                      -\sum_{i=1}^4\cos(t_i\log p)\right).
\]
Use radii
\[
  r_j=\begin{cases}
      2/3&2R_j\le A,\\
      2&R_j\ge B,\\
      1&\text{otherwise}.
       \end{cases}
\]
By (10),
\[
 \left|\sum_{\log p\in I_j}r_j\lambda w_p X_p\right|
       \le \rho+e_j,\qquad e_j\ge0,\qquad \sum_j e_j\ll1 .       \tag{13}
\]
To see this, the single frequencies and \(t_1+t_2\) have
summable costs. A cross frequency \(f=u,v\) costs at most
the full harmonic bin mass at \(R_j<1/|f|\), with summable
error on the remaining bins by the geometric bound
\(1/(R_j|f|)\). Thus the possible main coefficients of
\(\lambda\sum_{I_j}1/p\), before multiplication by \(r_j\),
are bounded by \(3/2,1,1/2\) on the small, middle and large
bins. At most two bins straddling transitions can instead
be charged in full to the error.

We need the following coefficient estimate **after** summing
the signed product within a bin. For every \(m\), the absolute
degree-\(m\) coefficient of
\(\prod_{\log p\in I_j}(1+r_j\lambda w_p X_p x)\)
is bounded by the degree-\(m\) coefficient of
\[
   \exp\left((\rho+e_j)x+\sum_{d\ge2}c_{jd}x^d\right),
   \quad
   c_{jd}=\frac1d\sum_{\log p\in I_j}|r_j\lambda w_p X_p|^d,
   \quad \sum_{j=1}^J\sum_{d\ge2} d c_{jd}\ll1 .                          \tag{14}
\]
In the last sum \(j\) runs from one through \(J\).
Expand the formal logarithm, use (13) on its linear term
and absolute values thereafter, and exponentiate.
For the last assertion \(M\) is large, \(|X_p|\le4\),
and the squared local weights are summable.

After normalizing the exponential series at \(x=1\), its
coefficient law is that of \(N_j+E_j\), with \(N_j\) as
in Section 2 and independent nonnegative extras consisting
of a Poisson variable of mean \(e_j\) and \(d\) times
Poisson variables of means \(c_{jd}\), all independent.
Thus \(\mathbb E\sum E_j=O(1)\). The total normalizers
in (14) cancel the original one up to a bounded factor,
since both are \(\asymp\exp(\rho J)\).
For \(\rho=1\), condition on the extras: if the enlarged
list satisfies (4), then
\(\min_{i\le J}S_i\ge-H-\sum E_j\). By (6), its probability
after averaging is \(O(h_J)\). For \(\rho>1\) the same
bound is trivial. Keeping this probability, rather than
bounding it by one at the transition, is essential.

To undo the radii, the cost on any allowed list
\((m_j)\) is at most
\[
 \prod_j r_j^{-m_j}
  \ll A^\theta\,\frac{B}{D}
       (1+\log(D/B))^{-a\log2},
           \qquad \theta=\rho'\frac{\log(3/2)}{\log2}<1 .        \tag{15}
\]
Indeed the \(2/3\) bins are a final segment of length at
most \(\log A/\log2\), and the 2 bins an initial segment
of length \(\log(D/B)/\log2+O_M(1)\). Apply (4) to these
segments. Consequently
\[
 \left|\mathbb E\,{\bf1}_G\prod_{p\mid g}X_p\right|
    \ll h_J A^\theta\,\frac{B}{D}
                (1+\log(D/B))^{-a\log2}.
\]
The change to \(t_1,u,v\) has unit absolute Jacobian. In the
two cross variables the integral of the last bound is
\(O(h_J/D)\), since \(\int_0^1 y^{-\theta}dy<\infty\) and
\[
 \int_0^1 \min(1,(Dz')^{-1})
          (1+\log\max(1,Dz'))^{-a\log2}dz'\ll D^{-1}.
\]
This proves (12) by Fourier inversion.

We record the consequence in a form covering the square-root
crossing in the arithmetic problem. Either use \(B_g\) alone,
or let \(t\in I=(1/2,3/4)\) and use
\[
       V_{g,t}(u)=B_g(u)-\mu(g)B_g(u-v(t)),\qquad
                    v(t)=v_0-\log t,\quad v_0\in\mathbb R .      \tag{16}
\]
In the first case write \(V_{g,t}=B_g\). The fourth bound
for \(\psi*V_{g,t}\) follows from (12) by translation and
the triangle inequality. Its square, integrated in \(t\)
and averaged on \(G\) with the indicator, is \(\gg h_J\).
Indeed (11) applies after integrating in \(t\): on the compact
band the mean of \(t^{i\xi}\) on \(I\) has modulus uniformly
less than one, so the mean squared multiplier in (16) is
bounded below for either sign and every \(v_0\). Apply
Hölder with the joint measure of \(g,t,u\), restricted by
\(G\). For \(f=\psi*V_{g,t}\),
\[
       h_J\ll \int |f|^2
             \le\left(\int |f|\right)^{2/3}
                    \left(\int |f|^4\right)^{1/3}.
\]
Young's inequality now gives
\[
          \mathbb E\,{\bf1}_G\int_I\|V_{g,t}\|_1dt
                    \gg h_J\sqrt D.                             \tag{17}
\]
For \(k\ge2\), \(\int b_g=0\) by (9) at zero. Thus the
positive and negative parts contribute equally to each
\(L^1\) norm in (17), even after multiplying by any sign
depending on \(g,t\). The support of \(V_{g,t}\) has length
\(O(D)\) by (8), regardless of the translation. Using
\(\mathbb P(G)\ll h_J\) and Hölder again yields
\[
 \begin{split}
    \mathbb E\,{\bf1}_G \int_I\!\int
              (\sigma(g,t)V_{g,t}(u))_+^sdu\,dt
               &\gg h_J D^{1-s/2},\\
    \mathbb E\,{\bf1}_G\|B_g\|_1^s&\gg h_J D^{s/2}
 \end{split}                                                     \tag{18}
\]
for either measurable choice \(\sigma(g,t)\in\{-1,1\}\).
To undo the normalization, \((2^{k/2})^s=\lambda^k\)
is exactly the change from \(w(g)\) to the odds of the
model. Since \(h_J\asymp\mathcal H_s(D)\), (18) proves
the lower estimates of (3) on these lists. For a general
large log cutoff use \(M2^J\) between \(cD/2\) and \(cD\)
with small fixed \(c>0\), which by (8) also ensures the
desired product cap. Increase \(M\) in advance to omit
a fixed finite list of primes.

## 5. Upper bounds for the integrated model

This section proves the two upper bounds in (3) and is not
needed for Theorem 1. Use all primes through \(e^D\), with
the original odds \(\lambda w_p\), and put
\[
   V=\log g,\quad W_g=|\{u:b_g(u)\ne0\}|,\quad
   Z(t)=\prod_{p\mid g}(1-\cos(t\log p)).
\]
In particular \(W_1=0\). For \(s=2\), Cauchy gives
\(\|B_g\|_1^2\le V\|B_g\|_2^2\). More generally,
\[
 \|B_g\|_1^s\le W_g^{s/2}\|B_g\|_2^s,\qquad
 \int |B_g|^s\le W_g^{1-s/2}\|B_g\|_2^s                         \tag{19}
\]
with powers zero interpreted as one. By the normalizer and
\(\|B_g\|_2^s\le1+\|B_g\|_2^2\), it suffices to prove
\[
 \mathbb E (W_g/D)^b(1+\|B_g\|_2^2)
             \ll_b\mathcal H_s(D)                               \tag{20}
\]
for \(0<b\le1\), and also for \(b=0\) if \(s>s_*\).

First, by (9) and Plancherel use the weight
\(Z(t){\bf1}_{g>1}\,dt/(2\pi t^2)\) for the square.
The following bounds hold for \(t>0\):
\[
 \mathbb E(1+V/D) Z(t){\bf1}_{g>1}\ll
 \begin{cases}
   D^{-\lambda}(tD)^2&0<t<1/D,\\
   t^\lambda&1/D\le t\le1,\\
   (\log(2+t))^{C_1}&t>1.
 \end{cases}                                                    \tag{21}
\]
Indeed below \(1/D\) remove the vacuum term from the numerator
Euler product. The sum of its nonconstant local coefficients
is \(O(t^2 D^2)\) by Mertens and partial summation, and the
same holds with a marked factor \(\log p/D\). For the second
range the numerator through log size \(1/t\) is \(O(1)\);
in the rest the cosine contributes \(O(1)\) to the log by
(10), whereas the constant contributes \(\lambda\log(Dt)+O(1)\).
At high frequencies use the trivial bound through log size
\(C_2\log^2(2+t)\), then (10), with \(C_2\) sufficiently large.
The normalizer is \(\asymp D^\lambda\). In the last two ranges
we may include \(g=1\): under the law biased by \(Z(t)\) the
odds are at most \(2\lambda w_p\), so every fixed moment of
\(1+V/D\) is bounded, by the exponential moment at one and
\(\sum_{p\le e^D}(\log p)/p\ll D\). This also holds without
bias. Since \(\lambda>1\), (21) proves (20) when \(s>s_*\),
and at the transition allows us to discard \(t<D^{-1/4}\)
at a cost \(O(D^{-(\lambda-1)/4})\).

Suppose now \(s=s_*, b>0\). We prove
\[
          \mathbb E_t (W_g/D)^b
              \ll_b (1+\log D)^{-1/2}(\log(2+t))^{C_3}            \tag{22}
\]
under the \(Z(t)\)-biased law for \(t\ge D^{-1/4}\), and
without bias with the last logarithmic factor omitted.
Integration using (21) then suffices.

For this purpose take the first \(K=\lfloor(\log D)/(2\log2)\rfloor\)
bins \(I_i=(R_i,2R_i]\), \(R_i=D2^{-i}\).
Except with probability \(O(D^{-\lambda/4}(\log(2+t))^{C_4})\)
there is a prime of \(g\) of log size at most \(R_K\).
Indeed the sum of the biased odds between log sizes
\(D^{1/4}\) and \(D^{1/2}\) is at least
\(\lambda(\log D)/4-O(1+\log\log(3+t))\). This follows by
(10), omitting sizes up to \(C_2\log^2(2+t)\) if needed.
The same argument without bias uses Mertens directly.
Thus absence costs an admissible error in (22) by Cauchy
and the moment bound for \(V/D\).

On presence of such a prime, for any \(0\le j\le K\)
the part of \(g\) of log-prime sizes at most \(R_j\) is
nontrivial (use \(R_0=D\)). Its signed sum is supported on
an interval of length at most its log. Adding the other
\(m_1+\cdots+m_j\) primes, where \(m_i\) are the bin counts,
produces at most \(2^{m_1+\cdots+m_j}\) translates. Hence,
with \(V_0\) the log of the product below or at \(R_K\),
\[
  W_g/D\le 2^{\sum_{i\le j}(m_i-1)}
        \left(\sum_{i=j+1}^K 2^{1+j-i}m_i+2^{j-K} V_0/R_K\right).
                                                                    \tag{23}
\]
By independent coupling each \(m_i\) is dominated by
\(N_i+E_i\) with the \(N_i\) independent Poisson of mean
one and \(E_i\) independent Poisson extras, independent also
of \(V_0\). Indeed each Bernoulli is dominated by a Poisson
variable of mean equal to the odds. By (10) and
\(\lambda\log2=1\), the sum of the positive excesses of
the bin means over one is \(O(1+\log\log(3+t))\): use
trivial bounds below \(C_2\log^2(2+t)\), and sum the
oscillatory bounds above since \(tR_K\ge D^{1/4}\).
Use \(O(1)\) without bias. All exponential moments at fixed
parameters of the total extras are thus at most a fixed
power of \(\log(2+t)\), and \(V_0/R_K\) has bounded first
moment independently.

Choose \(j\) in (23) to be the first minimum of
\(S_i=\sum_{r\le i}(N_r-1)\) through \(K\), including zero.
For \(j>0,\ S_j=-h<0\) this requires a first hit of \(-h\)
at \(j\), of probability \(O(h^2/(1+j)^{3/2})\). To see it,
in a cyclic list of total \(-h\) at most \(h\) starts
can first hit \(-h\) at the last step: between any two such
starts the partial height change is strictly negative
and greater than \(-h\), by the two proper segment tests.
Now use the Poisson point bound. This even gives
\(O(h/(1+j)^{3/2})\). For \(j=0\) take \(h=0\).
The suffix of length \(K-j\) must survive above or at zero.
The expectation of
\(1+\sum_{i>j}2^{1+j-i}N_i\) times that survival indicator
is \(O(1/\sqrt{1+K-j})\). In fact, for each term use
\(\mathbb E N_i f(N_i)=\mathbb E f(N_i+1)\) and then
(6) with initial height one. Raise (23) to \(b\le1\)
and bound the parenthesis to power \(b\) by one plus itself.
After averaging the extras and \(V_0\), it remains to sum
\(2^{-bh}(1+h)^2\) over \(h\ge0\) and
\[
             \sum_{j=0}^K (1+j)^{-3/2}(1+K-j)^{-1/2}
                                  \ll (1+K)^{-1/2}.
\]
This is (22) and finishes Theorem 2.

## 6. Lower bounds for ordinary integers

Set \(w(g)=1/g\) and take the lists \(G\) of Section 3 with
\(D\asymp l\) chosen small enough relative to \(l\) that
\(g\le Y^\eta\) by (8), for any required fixed
\(0<\eta<1/100\). Their primes can all exceed any fixed
constant. In particular \(\tau(g)=2^k\ll l^{C_5}\)
for these lists. By (18), for \(V_{g,t}\) as there, and
for either sign even if chosen separately for each \(g,t\),
\[
 \sum_{g\in G}\frac1g\int_I\!\int
      (\sigma(g,t)\,2^{k/2} V_{g,t}(u))_+^sdu\,dt
                    \gg l^{\lambda+1-s/2}\mathcal H_s(l).       \tag{24}
\]
We explain explicitly how to obtain \(X/l^2\) times this
mass. All prime replacements below can use the classical
prime number theorem alone, since on these lists there are
at most a power of \(l\) knots, regardless of their spacing.

First suppose \(Y\ge X^{1/3}\). Following [A, Section 11.4],
take \(n=gqr,\ n/X=t\in I\) with distinct primes
\(q,r\ge Y^{1-2\eta}\). These representations have multiplicity
at most two: \(g\) consists exactly of the smaller primes.
As \(qr>R\), the two partial terms are
\[
 M_R(n)=-b_g(\log(R/q))-b_g(\log(R/r)).
\]
For the continuous integral set \(u=\log(R/q)\) and
\(v(t)=\log(R^2/X)-\log t\). Then
\(\log(R/r)=\log g-u+v(t)\), and
\(b_g(\log g-w)=-\mu(g)b_g(w)\) off the knots, by
complementing divisors. This gives \(-2^{k/2}V_{g,t}(u)\)
in (16). If either term contributes, one prime variable
lies in \([R/g,R]\) and the other is at least \(X/(2gR)\);
both exceed \(Y^{1-2\eta}\) for large \(Y\). Thus the
continuous integral has no further cutoff in \(u\).
The Jacobian for \(dq\,dr\) is \(X/g\) in \(dt\,du\);
the two prime densities contribute \(\gg1/l^2\).

Here are error details. In either prime variable the
sign-part power of the displayed two-term expression,
with its interval restrictions, has total variation plus
supremum \(O(l^{C_6})\) on every line by the divisor bound
on \(G\). For fixed \(q\), replacing the prime sum over
\(r\) by \(dr/\log r\) costs
\(O(l^{C_6}e^{-c\sqrt l} X/(gq))\) by partial summation.
After summing \(1/q\) this is admissible; the second
replacement follows by fixing the now continuous \(r\).
The diagonal costs \(O(l^{C_6}\sqrt{X/g})\) per \(g\).
Since \(\sum_{g\in G}1/g\ll l\), all these errors are
smaller than \(Xl^{-A}\) for each fixed \(A\).
Knots on the original prime variables may be assigned their
exact values: variation controls the jumps and the continuous
integrals ignore endpoints. This proves the stated lower
bound from (24), for either sign separately.

If \(Y<X^{1/3}\), take squarefree \(h\le X^{1/12}\) with
every prime factor greater than \(Y\), including \(h=1\).
We have
\[
                      \sum_h 1/h\gg (\log X)/l .                \tag{25}
\]
When \(\log X\ll l\) the term one suffices. Otherwise use
the squarefree product with odds \(1/p\) on
\(Y<p\le X^{c_0}\) for a small fixed \(c_0>0\).
Its normalizer is \(\asymp c_0\log X/l\); the expected
\(\log h\) is at most \(2c_0\log X\), so Markov suffices.

Use \(n=ghqr\), \(q,r\) prime,
\(Y/(2g)\le q\le Y\), \(t=n/X\in I\).
Here \(r>X^{1/2}\) is unique, \(q\) is the largest
prime at most \(Y\), and all factors are squarefree and
pairwise coprime. At \(R=Y\) we get \(-b_g(\log(Y/q))\).
At \(R=X/Y\), use
\[
              M_R(n)=-\mu(n)\sum_{\substack{d\mid n\\d<n/R}}\mu(d)
                       \quad(n>1\ \text{squarefree}),             \tag{26}
\]
so we get \(\mu(g)\mu(h)b_g(\log(tY/q))\) with the open
step. Replace \(r\) first by its continuous prime density
and substitute \(t\); the cost per \(g,h,q\) is
\(O(l^{C_7}e^{-c\sqrt{\log X}}X/(ghq))\) by variation in
\(t\). The main lower bound carries \(X/(gh\log X)\)
times reciprocal \(q\)-mass. At fixed \(t\), replacing this
last sum by \(dq/(q\log q)\) in the weighted integrand
costs \(O(l^{C_7}e^{-c\sqrt l})\) before the prefactor.
Its main contribution is at least \(1/l\) times the
\(u\)-integral in (24) for \(V_{g,t}=B_g\), using
\(u=\log(Y/q)\) or \(\log(tY/q)\); the support is covered.
Since the upper bound matching (25) follows from Mertens,
the two total errors are again \(O_A(Xl^{-A})\), even for
unbounded \((\log X)/l\). Apply (24) separately for each
\(h\), then (25). This completes the ordinary lower bounds.

## 7. Lower bounds on the two prime rows

Write \(L=\log X\). We detail the transfer from (24), adapting
the lower sieve of [A, Sections 5 and 10]. Fixed prime
exclusions mean the primes dividing \(X\) on the reflected
row, or those dividing \(d\) on the shifted row. Choose \(M\)
in Section 3 above the logs of all these primes. In particular
the allowed primes are odd. Take a sufficiently small fixed
\(\kappa>0\) depending on \(\epsilon\), then choose
\(0<\eta<\kappa/4\) small enough, and set \(z=Y^\kappa\).
Use (24) with \(g\le Y^\eta\), and take
\[
  n=eq' = gq q',\qquad
  q\ \text{prime},\quad Y/(2g)\le q\le Y,\quad e=gq,\qquad
  P^-(q')>z,\qquad t=n/X\in I .
\]
Here \(q'\) is an integer, not necessarily prime; \(P^-\)
means the least prime factor, \(P^-(1)=\infty\).
Require \(p=X-n\) or \(p=n-d\) prime as applicable.
Discard \(q'\) with any divisor in \([Y^{1-\eta}/2,Y]\).
Thereafter \(g\) is exactly the part on primes at most \(z\)
and \(q\) is the unique possible marked prime. In particular
\(q\nmid q'\).

For \(T=Y\) or \(tY\), in the sum over divisors at most \(T\)
the terms avoiding \(q\) cancel: for each divisor of \(q'\)
all or none of its products with divisors of \(g\) enter,
by the discard. Terms using \(q\) cannot include a prime
of \(q'\), as \(qz>Y\). Thus the short value is
\(-b_g(\log(T/q))\), with the analogous open convention.
For squarefree \(n\), the long cut is handled by (26).
We need both signs of the short expression, allowing a
fixed reversal at the complementary cut after multiplying by
\(\mu(n)\).

For each \(g,q\) split \(I\) into cells of constant short
value, deleting the knots and any interval of length below
\(Y^{-3\eta}\). There are \(O(l^{C_8})\) intervals and
the desired positive-part powers are at most \(O(l^{C_8})\).
In the **continuous** total after summing with weights \(1/e\)
the short cells cost at most \(O(l^{C_9}Y^{-3\eta})\);
no discrete count is claimed on them. We assert a lower
bound on each retained interval \(I'\) of the form
\[
        c\,\frac{X|I'|}{L\varphi(e)\log z}
                       \quad\text{minus sieve remainders},      \tag{27}
\]
after the divisor discard. The remainders have total
\(O_A(XL^{-A})\) for any fixed \(A\), even weighted by the
chosen sign-part powers. Squarefree exceptions are removed
separately after restoring uniqueness.

Indeed sieve the prime slot, with prime logarithm weight,
in the required reduced residue modulo \(e\), removing
the primes up to \(z\) from \(q'\). The main scale is
\(X|I'|/\varphi(e)\); a sifting prime \(r\) outside the
fixed exclusions has density \(1/r\) if \(r\mid e\) and
\(1/(r-1)\) otherwise, by passing to \(er\). Excluded
primes cannot divide \(n\) in this central range. The
dimension-one linear sieve at level \(z^4\) therefore gives
a positive constant times the displayed scale divided by
\(\log z\), by the usual product condition and Mertens.
Remove the prime logarithm using the central range.
Choose \(\kappa\) so that
\(e z^4\le Y^{1+\eta+4\kappa}<X^{1/2-c_\epsilon}\).
The total discrepancy assertion follows from
Bombieri–Vinogradov with mobile endpoints. In detail, a
modulus \(m=ef\) occurs with multiplicity bounded by
\(O(l^{C_{10}}\tau(m)^2)\), including cell weights, since
\(q\) is distinguished in \(e\). For maximum prime-log
discrepancies \(\Delta_m\) through \(2X\) over endpoints and
reduced classes, the theorem gives the sum of \(\Delta_m\)
to any log saving at this shortened level, and
\(\sum \tau(m)^4\Delta_m\ll XL^{C_{11}}\) by
Brun–Titchmarsh and the elementary divisor product estimate.
Cauchy absorbs the weights. Prime powers in the standard
Mangoldt version cost \(O(X^{1/2}L^2)\) per modulus, admissible
at this level.

For a forbidden divisor \(v\mid q'\), put \(q'=vu\).
Use the upper sieve on the two forms \(u\) and \(X-evu\)
or \(evu-d\). The integer interval has length
\(X|I'|/(ev)\ge XY^{-2-4\eta}\gg X^{c_\epsilon}\).
Sift both forms through \(z\) and the prime form through
\(X^{c'_\epsilon}\), choosing \(c'_\epsilon\) small first
and \(\kappa\) still smaller. The count is
\[
              \ll \frac{X|I'|}{L\varphi(e)\,v\log z}.
\]
Indeed at nonexceptional primes there are two roots then one;
the fixed exclusions cost a constant, and losses at primes of
\(ev\) are \(O((e/\varphi(e))(v/\varphi(v)))\) in the product.
Here \(v/\varphi(v)\ll1\) since \(v\le Y\) is \(z\)-rough.
The dimension-at-most-two upper sieve can use a fixed high
power of \(X^{c'_\epsilon}\) as level, with integer errors
\(O(2^{\omega(m)})\) per squarefree modulus, negligible by
the length bound. The sum of \(1/v\) over such \(z\)-rough
integers in \([Y^{1-\eta}/2,Y]\) is
\(O((1+\eta l)/\log z)\), by a one-dimensional upper sieve
on dyadic intervals. This absorbs less than half the lower
main term on taking \(\eta\) sufficiently small after
\(\kappa\), proving (27).

After the discard a repeated prime must exceed \(z\).
Summing Brun–Titchmarsh over its square through prime size
\(X^{1/4}\), and counting integer multiples above that,
removes \(O(X/(zL)+X^{3/4})\) partners, negligible even
with the weight \(O(l^{C_8})\). Now sum (27) with the
desired weights, replacing \(1/\varphi(e)\) below by
\(1/(gq)\). At each \(t\), a prime harmonic sum on
\(Y/(2g)\le q\le Y\) gives at least \(1/l\) times the
corresponding integral on the log axis, with additive
error \(O(l^{C_{12}}e^{-c\sqrt l})\), by the same variation
argument as in Section 6 before cell deletion. Subtract
the continuous short-cell cost already given. Finally
(24) with \(V_{g,t}=B_g\) gives the lower bound
\[
           \gg \frac{X}{L l^2}\,
                    l^{\lambda+1-s/2}\mathcal H_s(l).
\]
This finishes Theorem 1.

## Inputs and distinctions

* [A] W. Aquila, [Fractional moments of the sharp Möbius divisor
  sum on integers and reflected primes](https://hexagonmath.org/pdf/2611.01098v1),
  v1, 26 November 2026. See especially pp. 1–3, Sections 5, 7,
  10 and 11. The sharp upper bound and the underlying signed
  frequency and arithmetic strategies are prior work. Section
  11.3 explicitly identifies the gap in the critical factor.
* [F] K. Ford, M. R. Gabdullin and K. Pratt,
  [Integers with many divisors in a dyadic interval](https://arxiv.org/abs/2611.15534),
  Theorem 1.1. For the underlying interval method see also
  K. Ford, [The distribution of integers with a divisor in a
  given interval](https://doi.org/10.4007/annals.2008.168.367).
* Related sharp-sum results include A. Granville,
  D. Koukoulopoulos and J. Maynard,
  [Sieve weights and their smoothings](https://arxiv.org/abs/1606.06781),
  and R. de la Bretèche, F. Dress and G. Tenenbaum,
  [Remarques sur une somme liée à la fonction de Möbius](https://doi.org/10.1112/mtk.12021).
  P. Letendre, [Truncated convolution of Möbius function and
  multiplicative energy of an integer](https://arxiv.org/abs/1903.05629),
  studies cutoff integration for a fixed integer; (3) uses a
  logarithmic cutoff and averages over prime-factor lists.
* We use the classical prime number theorem with remainder,
  Mertens' estimates, the linear and upper-bound sieves,
  Brun–Titchmarsh and Bombieri–Vinogradov. No critical-line
  hypothesis is used. These are paper proofs, not Lean proofs.
  The reflected sums have one prime variable; the result does
  not give the signed two-label B22 estimate for every target.

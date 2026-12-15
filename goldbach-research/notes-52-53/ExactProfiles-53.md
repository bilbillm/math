# Exact small-prime profiles inside the B22 deep sums

**Candidate 53.** 15 December 2026 UTC. AI-assisted paper draft.
For every large even target one may sort the two short labels by
their **entire** small-prime parts, with multiplicities. The error
in replacing the deep coefficient by the prime equation is small
even in total variation over the pairs of profiles, with gates varying by cell
and the exact label gcd also recorded. We first prove a
bound for a single pair of labels. Its scale is the physical
progression length, up to divisor and logarithmic losses, although
the deep integral includes every offset. No zero hypothesis is used.

## 1. Statement

Write \(L=\log n,\ Q=\lfloor n^{1/3}\rfloor,\ U=\lfloor n^{1/16}\rfloor\)
and \(H=256Q\lfloor\log_2(n+2)\rfloor^2\). As before \(n\) is a
sufficiently large even integer,
\(n^{1/4}<a,b\le Q,\ \alpha(a)=-\sum_{d\mid a,d\le U}\mu(d)\).
Write \(e(x)=\exp(2\pi ix)\) and
\[
 W=\bigcup_{\substack{s\le Q\\r\bmod s}}^{*}
   \{\vartheta\in\mathbb T:\|\vartheta-r/s\|\le H/(sn)\}.
\]
The fractions are reduced, \(s\ge1\), and integration is on the
circle with mass one. For each fixed label pair use
\[
 \begin{split}
  P_{a,b}&=\sum_{\substack{p,l>U\ {\rm prime}\\ ap+bl=n}}\log p\log l,\\
  D^R_{a,b}&=\int_{\mathbb T\setminus W}
                  F_a(\vartheta)F_b(\vartheta)e(-n\vartheta)\,d\vartheta,\\
  F_a(\vartheta)&=\sum_{U<i\le n/a}R(a,i)e(ai\vartheta),\\
  R(a,i)&=\Lambda(i)\quad\text{or}\quad
         V(a,i)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(i),\\
  d_a&=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\right\rfloor .
 \end{split}
\]
Here the convolution is Dirichlet convolution. In particular the
deep sums have not lost their zero offsets.

Let \(\mathcal S\) be a set of primes and put
\(a_{\mathcal S}=\prod_{p\in\mathcal S}p^{v_p(a)}\).
The cell index is
\[
                 \nu(a,b)=(a_{\mathcal S},b_{\mathcal S},(a,b)).
\]
As usual parentheses in an arithmetic argument denote gcd and
brackets denote lcm. A gate \(\mathcal B\) imposes three arbitrary
intervals, in \(a,b,\log(b/a)\), with any endpoint conventions.
For \(X=P,D^\Lambda,D^V\) put
\[
      X_\nu(\mathcal B)=\sum_{\substack{\nu(a,b)=\nu\\\mathcal B}}
                           \alpha(a)\alpha(b)X_{a,b}.
\]

**Theorem 1.** Fix \(0<\rho<1\). For **any** set
\[
   \mathcal S\subseteq\{p:p\le\exp(L^\rho)\}\cup\{p:p\mid n\}
\]
and either \(R=\Lambda,V\), one has, with \(c=c(\rho)>0\),
\[
 \sum_\nu \sup_{\mathcal B}|D^R_\nu(\mathcal B)-P_\nu(\mathcal B)|
      \ll_\rho n\exp\left(-c\min\left\{
        L^{3/5}(\log L)^{-1/5},\ L^{1-\rho}\log L\right\}\right).
                                                                  \tag{1}
\]
There is also a version with larger prime sets. For any fixed
\(J>0\) the left side is \(O_J(nL^{-J})\) if
\[
  \mathcal S\subseteq
   \{p:p\le\exp(L\log\log L/(C_J\log L))\}\cup\{p:p\mid n\},       \tag{2}
\]
where \(C_J>0\) is sufficiently large. No compatibility between
the gates of different cells is assumed. In particular a bounded
complex function of the two profiles and their label gcd may be
inserted. It need not split between the sides. If \(\mathcal S\)
includes every prime divisor of \(n\), then the other two gcds
\((a,n),(b,n)\) of Note 52 are already known in each cell.

The comparison in (1) is not an upper bound of the same size on
the coefficients themselves. One purpose is to perform the
marked-label deletion on the original deep sums; see Section 6.
The saving \(n^{599/600+o(1)}\) off the gcd diagonal in Note 52
without the extra profile resolution is a separate result.

## 2. Coprime numerators and the single-pair bound

We prove the following estimate for two arbitrary complex
sequences \(u_i,v_j\), supported on \(1\le i\le n/a\),
\(1\le j\le n/b\), respectively, and satisfying
\(|u_i|\le L\tau(i),\ |v_j|\le L\tau(j)\), with \(\tau\)
the divisor count. Write
\(A(\vartheta)=\sum_i u_i e(ai\vartheta)\),
\(B(\vartheta)=\sum_j v_j e(bj\vartheta)\).
For an absolute constant \(C\),
\[
 \left|\int_E A(\vartheta)B(\vartheta)e(-n\vartheta)\,d\vartheta\right|
        \ll \frac{n(a,b,n)}{ab}\ L^C \tau(a)^C\tau(b)^C
                       \quad (E=W,\ \mathbb T,\ \mathbb T\setminus W).
                                                                  \tag{3}
\]
Here \(n(a,b,n)\) denotes \(n\) **times** the gcd of three
integers. In particular (3) bounds \(P_{a,b},D^R_{a,b}\),
without the label weights. Indeed the prime and von Mangoldt
weights satisfy the envelope, and
\(|V(a,i)|\le\sum_{d\mid i}\sum_{m\mid i/d}\Lambda(m)
 \le\tau(i)\log i\).

We use the progression estimate, for \(N\ge2,\ K\le\sqrt N\)
and any residue \(j_0\),
\[
    \sum_{\substack{1\le j\le N\\ j\equiv j_0\bmod K}}\tau(j)^2
              \ll (N/K)\tau(K)^{C}(\log(2N))^C.                 \tag{4}
\]
To prove it, group the prime factors of \(j\), with repetition.
At most two exceed \(N^{1/3}\). Group the others greedily into
consecutive blocks of product at most \(N^{1/3}\), starting a
new block only when the next factor would exceed this cap.
Each pair of consecutive blocks has product exceeding \(N^{1/3}\),
so there are at most six blocks. By submultiplicativity,
\[
        \tau(j)^2\ll\sum_{\substack{d\mid j\\d\le N^{1/3}}}\tau(d)^{12}.
\]
Count the multiples of \(d\) in the stated progression by
\(1+N(d,K)/(dK)\). The first part contributes at most
\(N^{1/3}(\log(2N))^{O(1)}\). In the second, expand
\((d,K)=\sum_{r\mid d,r\mid K}\varphi(r)\) and use
\(\tau(rm)\le\tau(r)\tau(m)\). This proves (4), using throughout
\(\sum_{d\le X}\tau(d)^h/d\ll_h(\log(2X))^{2^h}\) for fixed
positive integers \(h\).

On the full circle, require \((a,b)\mid n\) and use Cauchy
on the equation \(ai+bj=n\). Each variable lies in a single
residue class, of modulus \(b/(a,b)\) or \(a/(a,b)\).
Equation (4) applies since \(n/a,n/b\ge Q^2\); it gives (3).
It remains to prove the wide-arc bound. The arcs are disjoint
for large \(n\) since \(2HQ<n\).

Group denominators \(s\) by
\[
      G=(a,s),\qquad G'=(b,s),\qquad W_0=[G,G'],\qquad s=W_0m.
\]
At a fixed offset \(\beta\), expand the reduced-numerator
condition **only on the part not already enforced modulo**
\(m\). For any function \(f\) on the circle,
\[
 \sum_{r\bmod W_0 m}^{*} f(r/(W_0m))
   =\sum_{\substack{d\mid W_0\\(d,m)=1}}\mu(d)
         \sum_{\substack{r\bmod (W_0/d)m\\(r,m)=1}}
                          f(r/((W_0/d)m)).                        \tag{5}
\]
Indeed impose \((r,m)=1\) first, then use inclusion-exclusion
for \((r,W_0)=1\). We retain the **original** integration
radius \(H/(W_0mn)\) in each term.

Fix \(G,G',d\). Put
\[
 \ell=W_0/d,\quad g=(a,\ell),\quad h=(b,\ell),\quad t=(g,h),
 \qquad K=\ell/g=h/t,\quad K'=\ell/h=g/t.
\]
For the permitted \(m\) one has
\[
    (\ell m,a)=g,\qquad(\ell m,b)=h,\qquad
             [g,h]=\ell,\qquad (a/g,m)=(b/h,m)=1 .
\]
Indeed for each prime dividing \(m\), its exponent in \(W_0\)
equals the maximum of its exponents in \(a,b\): \(s=W_0m\)
has strictly greater exponent than \(W_0\). Such a prime does
not divide \(d\). At all other primes the assertions follow
from \(\ell\mid W_0\mid[a,b]\).

For each reduced residue modulo \(m\), the inner sum of (5)
includes all its \(\ell\) lifts. Their sum kills every pair
\(i,j\) except those satisfying \(ai+bj\equiv n\bmod\ell\).
This requires \(t\mid n\). If so, the condition is exactly
\[
                 ai\equiv n\bmod h,\qquad bj\equiv n\bmod g ,
\]
since \([g,h]=\ell\) and \((a,h)=(b,g)=t\). Each side thus
has one fixed residue class, \(i\equiv i_0\bmod K\),
\(j\equiv j_0\bmod K'\), independent of \(m\). Insert these
two restrictions into \(A,B\) before applying Cauchy to
the sum over denominators, numerators and offsets. The
restrictions are justified only after summing all the lifts.

## 3. The transformed arcs retain their spacing

On the first side write \(i=i_0+Kz\). After removing a phase
of modulus one the sum is the trigonometric polynomial with
coefficients \(u_{i_0+Kz}\), at frequency
\[
                (a/g)r/m+aK\beta .
\]
The centers for a fixed \(m\) run through the reduced residues
divided by \(m\), each with multiplicity \(\ell\).
The half-length in the transformed variable is \(D/m\), where
\(D=aKH/(W_0n)\), and \(m\le M_0=Q/W_0\). For large \(n\),
\(D<1/4\). Across **all** these denominators the transformed
intervals about distinct reduced fractions have overlap
\[
         O(1+D M_0)=O(1+aKHQ/(W_0^2 n))=O(L^2),                  \tag{6}
\]
since \(K\le W_0,\ a\le Q\). For example, those with
\(m<1/(2D)\) are disjoint by separation \(1/(mm')\).
At \(M\le m<2M,\ M\ge 1/(2D)\), the overlap is
\(O(1+DM)=O(DM)\) by spacing \(1/(4M^2)\). Sum geometrically.
This proof also covers a single torus arc at denominator one.

After the change of variables Parseval and (4) give
\[
 \begin{split}
 &\sum_m\sum_{\substack{r\bmod\ell m\\(r,m)=1}}
     \int_{|\beta|\le H/(W_0mn)}
     \left|\sum_{i\equiv i_0\bmod K}u_i e(ai(r/(\ell m)+\beta))\right|^2
          \,d\beta\\
 &\hspace{10mm}\ll\frac{\ell L^2}{aK}\sum_{i\equiv i_0\bmod K}|u_i|^2
          \ll\frac{\ell n}{a^2K^2}L^{C}\tau(K)^C .
 \end{split}                                                       \tag{7}
\]
The \(m\)-sum still has its group restrictions. The second
side has the corresponding bound with \(b,K'\). Taking the
geometric mean, the factor left from the two lifted waves is
\(\ell/(KK')=t\), and \(t\mid(a,b,n)\). Since \(K\mid b\),
\(K'\mid a\), and there are at most
\(\tau(a)^2\tau(b)^2\) choices of \(G,G',d\), this proves (3)
after enlarging \(C\). Both the residue-class restriction and
the retained primitivity modulo \(m\) are important: discarding
either too early could cost a power rather than a divisor factor.

## 4. Total variation and the truncated profile expansion

Let \(R_0=n^\kappa,\ \kappa=1/2400\). For a positive integer
\(r\), write \(r\in\langle\mathcal S\rangle\) when it has no
prime factor outside \(\mathcal S\). For a cell \((u,u',g)\)
the exact indicator is obtained by multiplying the three sums
\[
 \sum_{\substack{u\mid r\mid a\\r\in\langle\mathcal S\rangle}}\mu(r/u),
 \qquad
 \sum_{\substack{u'\mid r'\mid b\\r'\in\langle\mathcal S\rangle}}\mu(r'/u'),
 \qquad
                  \sum_{g\mid v\mid(a,b)}\mu(v/g).                \tag{8}
\]
Use only smooth \(u,u'\) in this formula. Truncate \(r,r',v\)
at \(R_0\). No error is made unless
\[
    a_{\mathcal S}>R_0,\qquad b_{\mathcal S}>R_0,\qquad
                  \text{or}\quad (a,b)>R_0,                     \tag{9}
\]
where at least one of the three conditions is meant. At a
fixed \(a,b\) the sum over all cells of the absolute indicator
errors is at most \(1+\tau(a)^4\tau(b)^4\), by summing first
over divisors of each \(r,r',v\). Thus even with independent
gates, (3) bounds the error for either \(P\) or \(D^R\) by
\[
  \ll n L^{C_1}
         \sum_{\substack{a,b\le Q\\\text{one of (9)}}}
                \frac{(a,b,n)}{ab}\tau(a)^{C_1}\tau(b)^{C_1} ,
                                                                    \tag{10}
\]
for some absolute positive integer \(C_1\), absorbing both label weights.

The last alternative of (9) contributes \(O(n^{1-\kappa+o(1)})\)
to (10). Indeed the divisor factors are \(n^{o(1)}\),
and grouping by \(h=(a,b)\) costs at most \(O(L^2)\) times
\[
       \sum_{h>R_0}\frac{(h,n)}{h^2}
        \le \sum_{d\mid n} d\sum_{\substack{h>R_0\\ d\mid h}}h^{-2}
                   \ll\tau(n)/R_0 .
\]
For the first two alternatives and \(0<\delta\le1/4\), Rankin's
inequality bounds (10) by
\[
     n L^{C_2}
       \exp\left(-\kappa\delta L+
         C_2\sum_{\substack{p\le Q\\ p\in\mathcal S}}p^{-1+\delta}\right)
                                                                    \tag{11}
\]
up to an absolute constant. For example insert
\(R_0^{-\delta} a_{\mathcal S}^\delta\), expand
\((a,b,n)=\sum_{d\mid a,b,n}\varphi(d)\), and set
\(a=di,b=dj\). The sums of \(\tau(i)^{C_1}i_{\mathcal S}^\delta/i\),
\(\tau(j)^{C_1}/j\) and
\(\tau(d)^{2C_1}d_{\mathcal S}^\delta/d\) are bounded by
Euler products with local factors
\(1+O_{C_1}(p^{-1+\delta{\bf1}_{p\in\mathcal S}})\).
The prime reciprocal sum without the tilt is \(O(\log L)\).
All constants in (11) are independent of the prime set.

For (1) choose \(\delta=(1-\rho)\log L/(2L^\rho)\).
The sum in (11) is \(O(L^{(1-\rho)/2}\log L)+o(1)\), using
Mertens through \(\exp(L^\rho)\) and at most \(O(L)\) prime
divisors of \(n\) above this point. Thus (11) saves
\(\exp(-c_\rho L^{1-\rho}\log L)\).
For (2) write \(z=\exp(L\log\log L/(C_J\log L))\) and take
\(\delta=C_J\log L/(2L)\). The contribution above \(z\) is
again \(o(1)\). Below it, use
\[
 \sum_{p\le z}\frac{p^\delta-1}p
 \le\delta z^\delta\sum_{p\le z}\frac{\log p}p
      \ll(\log L)^{1/2}\log\log L=o(\log L).
\]
The remaining ordinary harmonic prime sum is \(O(\log L)\)
with an absolute constant. Choosing \(C_J\) sufficiently large
gives \(O_J(nL^{-J})\) in (11). This finishes the tail estimates.

## 5. The retained cells

An address now consists of \(r,r',v\le R_0\) and
\(u\mid r,\ u'\mid r',\ g\mid v\), with the smoothness
requirements in (8). There are \(O(R_0^3 L^3)\) addresses.
Put \(K=[r,v],\ K'=[r',v]\), both at most \(R_0^2\).
The left weight is
\[
     \alpha(a){\bf1}_{K\mid a}
                 =-\sum_{d\le U}\mu(d){\bf1}_{[d,K]\mid a}
\]
and similarly on the right. Collecting equal lcms gives
divisor coefficients of size \(n^{o(1)}\), of length at most
\(UR_0^2<n^{1/10}\). Thus Note 51, Theorem 1 with its
separated reference (4), gives for each address
\[
        P-D^\Lambda
            =\mathcal G(\mathcal B)\mathcal R(K,K')
              +O\left(n^{239/240+o(1)}R_0^4\right),              \tag{12}
\]
with the Möbius signs in (8) still to be applied.
Here \(\mathcal G\) is the real prime volume of Note 52, (1),
bounded by \(O(nL^4)\), and \(\mathcal R(K,K')\) is the
periodic mean of \(\alpha(x)\alpha(n-x)\) with
\(K\mid x,\ K'\mid n-x\). To be explicit, the theorem in
Note 51 is applied to the **prime** version; the
\(\Lambda\)-replacement additionally costs \(n^{11/12+o(1)}\)
by its Section 8 with these individual label tests. For \(V\)
the prior separated mixed bounds there add at most
\(n^{255/256+o(1)}\), since the only extra tests are
\(K\mid a,\ K'\mid b\) and the original gate intervals.
After summation the errors are
\[
      \ll n^{239/240+o(1)}R_0^7+n^{255/256+o(1)}R_0^3
                                 \ll n^{1-1/800+o(1)} .
\]

We check that the absolute sum of all arithmetic means in (12)
is small. By the congruence-density identity of Note 52, (11),
\[
 \mathcal R(K,K')=\sum_{s\ge1}c_s(n)\eta_{s,K}\eta_{s,K'},
 \qquad
 \eta_{s,K}=-\sum_{\substack{d\le U\\s\mid[d,K]}}
                  \frac{\mu(d)}{[d,K]},
\]
where \(c_s\) is a Ramanujan sum. For fixed \(K,K'\) the
number of addresses is at most \(\tau(K)^4\tau(K')^4\):
\(r,u,v,g\) all divide \(K\) and \(r',u'\) divide \(K'\).
Write \(F=L^{3/5}(\log L)^{-1/5}\). From Note 52, Section 5,
\[
 |\eta_{s,K}|\ll \frac{\tau(K)}{[s,K]}e^{-cF}
                 \quad(s\le n^{1/32}),
 \qquad
 |\eta_{s,K}|\le \frac{n^{o(1)}}{[s,K]}\quad(\text{all }s).
\]
The first bound does not require \(K\mid n\): formula (13)
there is valid for any \(K\), and its length condition holds
since \(K\le R_0^2<n^{1/120}\). The second follows by
collecting the lcms. For every fixed integer \(b\ge1\),
\[
        \sum_{K\le R_0^2}\frac{\tau(K)^b}{[s,K]}
           \ll_b L^{2^b}\frac{\tau(s)^{b+1}}s .
\]
Group by \(j=(s,K)\) and write \(K=jm\).
Using \(b=5,\ |c_s(n)|\le s\) and the divisor harmonic
estimate gives a total \(\ll L^{O(1)}e^{-2cF}\) in the small
\(s\) range. For \(s>n^{1/32}\), use \(b=4\), the second
bound, and
\(\sum_{s>Y}|c_s(n)|/s^2\ll\tau(n)/Y\).
Only \(s\le UR_0^2\) are relevant, so all divisor losses are
\(n^{o(1)}\) here. This part saves a fixed power. These
estimates prove Theorem 1 after (10)–(12).

## 6. Consequences at every sufficiently large even target

**Corollary 2 (deleting the marked part inside the integral).**
Fix \(0<\varepsilon<1\). Let \(\omega(a)\) be the set of
occupied bands, with all bands eligible. Specifically
\(0\le j<J_0=\lfloor(1/2-\varepsilon/4)\log_2 L\rfloor\)
is occupied if some prime \(p\mid a,\ p\nmid n\) has
\[
          2^j L^{\varepsilon/8}<\log p
                       \le2^{j+1}L^{\varepsilon/8}.
\]
Record the index
\[
        \sigma=(\omega(a),\omega(b),(a,b),(a,n),(b,n)).
\]
A set is marked at threshold \(k\) if it contains \(2k\)
indices with pairwise differences at least three in absolute
value. A cell \(\sigma\) is marked if either set is marked.
Define \(D^R_\sigma(\mathcal B)\) by aggregating the indicated
label pairs in the original sum. For every fixed \(A>0\) there
is a fixed \(k=k(A,\varepsilon)\) such that
\[
       \sum_{\sigma\ {\rm marked}}\ \sup_{\mathcal B}
                     |D^R_\sigma(\mathcal B)|\ll_{A,\varepsilon} nL^{-A}.
                                                                  \tag{13}
\]
Thus the entire separated gate can be reduced to **two
unmarked labels** while retaining both original long weights,
the exact deep mask and all offsets. The remaining signed sum
is not estimated by (13).

Indeed take \(\rho=1/2\) and include all primes through
\(\exp(\sqrt L)\) and all divisors of \(n\) that are prime in
\(\mathcal S\). Each \(\sigma\) is determined by \(\nu\).
Aggregation therefore transfers (13) to the physical equation
at a cost bounded in (1). For the physical part discard records
with \(\min(p,l)\le2Q\) at cost \(n^{2/3+o(1)}\) altogether,
so the gcd triple is diagonal. There are
\(2^{2J_0}\le L\) pairs of occupation sets.

For each fixed marked pair apply the simultaneous marked proof
of Note 52, Section 6, with the numerical gates depending on
the diagonal gcd. Orient a marked side to the left. The
additional conditions fixing both **whole sets** need no
further restriction on the active variables. On the left, in
the notation \(a=yr\) of that proof, the occupied set is
\(\omega(r)\) union the predetermined active indices. On the
right \(b=smj\), where \(m\) has no prime at most \(\exp(L^{3/4})\),
so the occupied set is \(\omega(sj)\). Both are separate
record tests. They apply to complete cells as well. If both
sets are marked use the left orientation only.

For any desired saving \(L^{-B}\) per pair the fixed leakage
parameter \(D_0\) in Note 52 can be taken larger than
\(C_*+2B+100\). The excluded positions cost
\(\ll nL^{(C_*-D_0)/2}\) by the squared envelope of Note 31.
The squared marked-row saving \(1000(D_0+1)\) absorbs both
the cell count and this desired power. Fix \(B=A+2\) before
selecting \(k\); the estimates do not depend on which occupied
sets were specified. Summing over them proves (13).

**Corollary 3 (least-prime profile).** For fixed
\(0\le\rho,\rho'\le1/2\) impose
\[
             P^-(a)\le\exp(L^\rho),\qquad
             P^-(b)\le\exp(L^{\rho'}),
\]
where \(P^-\) denotes least prime. A star in either slot
removes that test. Define
\[
 \begin{split}
   \lambda&=1/\log2,\qquad \delta=1-\lambda+\lambda\log\lambda,\\
   c_\rho&=\min(2,2(1-\rho)/\log2),\\
   r_\rho&=2-\rho-\tfrac12c_\rho(1+\log(2/c_\rho)),\qquad
              r_*=r_{1/2}=(1+\delta)/2 .
 \end{split}
\]
For the filtered coefficient on any gate as in Section 1,
\[
              |D^{R;\rho,\rho'}(\mathcal B)|
                  \ll n(1+|I|) L^{1-r_\rho-r_{\rho'}+o(1)}.     \tag{14}
\]
The bound is \(nL^{-r_\rho-r_{\rho'}+o(1)}\) on two single
label dyads with arbitrary interval restrictions inside them.
Indeed these filters are functions of the profiles in (1)
at exponent \(1/2\). Apply Note 50, Theorem 1, to the
physical sum, summing the dyadic version over at most
\(O(L(1+|I|))\) dyad pairs as needed. In contrast to an
unfiltered comparison this transfers each of its two-sided
least-prime tests to both deep sums.

## Sources and scope

* [Official separated decomposition](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933).
  The prior full-matrix mixed estimates in Note 51, Section 8,
  are needed for the \(V\) comparison, not for (3).
* skayla2007, [balanced short-factor proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794).
  The marked-row input in Corollary 2 is the earlier theorem
  B22BalancedMarked.marked_row_pairing_verified in
  [ShortWindowScales.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1569-L1589).
  The related [B23 marked-window reference proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9244)
  concern another cell. The active-prime mechanism and the
  complete-cell argument are not new here.
* Note 31, *Moving ratio windows in the B22 correlation*,
  Sections 2–4, SHA-256
  304a5c42c29ff034d97fdab073018644aa9926de287bf5e9bb3ca175322da70a;
  Note 50, *Least-prime strata and a sharp absolute-mass
  obstruction in B22*, SHA-256
  fd905d8b6565f9ce0f784d940449946ad8185ceadfc6720a9ad6788b5de34c09.
* Note 51, *A pointwise bridge from the B22 deep arcs to
  lattice discrepancy*, SHA-256
  d105e4839429b4922852a462e15629c37f2cb44951233699cc19b8c097a86804;
  Note 52, *A simultaneous gcd screen for the two B22 deep
  coefficients*, SHA-256
  329c3eb4673334c686b2afe6c67d334a2c2a10080335ba1f9c6873624d3cfc0d.
  We use the periodic-mean estimate of its Section 5, not any
  unproved hypothesis about the zeta function.
* This is a paper argument, not a full Lean verification. The
  pointwise signed estimate on the entire separated region
  has not been proved here.

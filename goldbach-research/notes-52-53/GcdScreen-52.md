# A simultaneous gcd screen for the two B22 deep coefficients

**Candidate 52.** 15 December 2026 UTC. AI-assisted paper draft.
The equation \(ap+bl=n\), for primes larger than the labels,
forces \((a,b)=(a,n)=(b,n)\). In the original deep sums the
equation is **not** imposed. We show that every off-diagonal
class can nevertheless be discarded, with a power saving even
after choosing different gates and summing absolute class errors.
On the nontrivial diagonal the moving-window exponent reaches
every value below one. No hypothesis on zeros is needed.

## 1. The screen and the window bounds

Take a sufficiently large even integer \(n\), and put
\[
 L=\log n,\quad U=\lfloor n^{1/16}\rfloor,\quad Q=\lfloor n^{1/3}\rfloor,
 \qquad \alpha(a)=-\sum_{d\mid a,\ d\le U}\mu(d).
\]
The labels are integers \(n^{1/4}<a,b\le Q\). Write
\[
  \mathfrak c(a,b)=((a,b),(a,n),(b,n)),\qquad
  \mathcal C=\{(g,h,k): 1\le g,h,k\le Q,\ h\mid n,\ k\mid n\}.
\]
Parentheses within a component denote gcd. Write \(g^\circ=(g,g,g)\)
and call these classes diagonal. A gate \(\mathcal B\) consists
of three arbitrary intervals
\[
                 a\in A,\qquad b\in B,\qquad \log(b/a)\in I .
\]
All endpoint conventions are allowed. The intervals may depend on
both \(n\) and the class, and can be clipped to the possible ranges.
Use \(\sum_{\mathfrak c,\mathcal B}\) for the sum over label
pairs of the given class subject to this gate. Put
\[
 P_{\mathfrak c}(\mathcal B)
   =\sum_{\mathfrak c,\mathcal B}\alpha(a)\alpha(b)
      \sum_{\substack{p,l>U\ {\rm prime}\\ap+bl=n}}\log p\log l .
\]
As in Note 51 set \(H=256Q\lfloor\log_2(n+2)\rfloor^2\),
\(e(t)=\exp(2\pi it)\), and
\[
 W_n=\bigcup_{\substack{1\le s\le Q\\ r\bmod s}}^*
       \{\theta\in\mathbb T:\|\theta-r/s\|\le H/(sn)\},
 \qquad J_n(m)=\int_{\mathbb T\setminus W_n}e(m\theta)\,d\theta .
\]
Use reduced fractions and probability measure on the circle. Define
\[
 D_{\mathfrak c}^R(\mathcal B)=
 \sum_{\mathfrak c,\mathcal B}\alpha(a)\alpha(b)
 \sum_{\substack{i,j>U\\ai,bj\le n}} R(a,i)R(b,j)J_n(ai+bj-n)
\]
with the offset zero included. The two choices are
\[
 \begin{split}
 \Lambda(a,i)&=\Lambda(i),\\
 V(a,i)&=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(i),\qquad
 d_a=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\right\rfloor ,
 \end{split}
\]
using Dirichlet convolution and strict truncation. The original
separated gate uses both components of
\(|\log(b/a)|>(1+L)^{3/50}\), with no further label cuts.

The following signed mean uses the same divisor formula for
\(\alpha\) on **all** integers, including zero. Take an average
over one full period, for example modulo \([n,1,2,\ldots,U]\),
where brackets denote lcm. For each \(p,l\) let \(I_{p,l}\)
be the real \(x\in[1,n-1]\) for which \(a=x/p,\ b=(n-x)/l\)
pass the label ranges and \(\mathcal B\). Put
\[
 \begin{split}
 \mathcal R_g&=\operatorname{avg}_x\,
       {\bf1}_{(x,n)=g}\alpha(x)\alpha(n-x),\\
 \mathcal G(\mathcal B)&=
   \sum_{p,l>U\ {\rm prime}}\frac{\log p\log l}{pl}
                         |I_{p,l}|.
 \end{split}                                                     \tag{1}
\]
The bars inside the second line mean real length, without a gcd
or integrality test. In particular \(\mathcal G\ll nL^4\).
Write \(X\lesssim Y\) for \(X\ll_\epsilon n^\epsilon Y\) for
every fixed \(\epsilon>0\).

**Theorem 1 (simultaneous transfer).** For either \(R=\Lambda,V\),
put \(M_{g^\circ}(\mathcal B)=\mathcal R_g\mathcal G(\mathcal B)\)
and \(M_{\mathfrak c}=0\) otherwise. Then
\[
 \sum_{\mathfrak c\in\mathcal C}\sup_{\mathcal B}
 \left|D_{\mathfrak c}^R(\mathcal B)-P_{\mathfrak c}(\mathcal B)
                               +M_{\mathfrak c}(\mathcal B)\right|
                                  \lesssim n^{599/600}.          \tag{2}
\]
Consequently
\[
 \begin{split}
 \sum_{\mathfrak c\ {\rm off\ diagonal}}\sup_{\mathcal B}
                      |D_{\mathfrak c}^R(\mathcal B)|
                           &\lesssim n^{599/600},\\
 \sum_{\mathfrak c\in\mathcal C}\sup_{\mathcal B}
      |D_{\mathfrak c}^R(\mathcal B)-P_{\mathfrak c}(\mathcal B)|
                  &\ll n\exp(-cL^{3/5}(\log L)^{-1/5})
 \end{split}                                                     \tag{3}
\]
for some absolute \(c>0\). The first line includes **all**
\(g\nmid n\). The second line does not hide \(n^{o(1)}\) in
its estimate.

**Theorem 2 (the nontrivial diagonal).** For \(0\le w\le L\),
\[
 \sum_{\substack{g\mid n\\1<g\le Q}}\ 
  \sup_{\mathcal B:\ |I|\le w}
    \left(|P_{g^\circ}(\mathcal B)|+
          |D_{g^\circ}^\Lambda(\mathcal B)|+
          |D_{g^\circ}^V(\mathcal B)|\right)
                   \ll n(1+w)L^{-1+o(1)} .                       \tag{4}
\]
Here \(L^{o(1)}\) allows every fixed positive exponent loss.
If the two label intervals must each lie in a single dyad, the
bound is \(nL^{-2+o(1)}\), even if the dyads vary with \(g\).
For any fixed \(\theta>0\), the terms of (4) with
\[
       g>\exp(\theta(\log L)^2)
                  \quad\text{or}\quad P^+(g)>L^{1+\theta}         \tag{5}
\]
have sum \(o(n)\) even for \(w=L\). Here \(P^+\) is the
largest prime factor.

Thus for the **original** deep coefficients the noncoprime-label
part \((a,b)>1\), including the even-even part on its own,
is \(o(n)\) on arbitrary windows of length \(L^\eta\) with
any fixed \(\eta<1\). Indeed take the desired classes in (3)–(4);
on the diagonal for even \(n\) the parity of both labels is that
of \(g\). In particular this transfers the physical even-even
conclusion of Note 50 to the deep coefficients. On the entire
separated region only the diagonal outside (5) need be kept.
This still includes \(1^\circ\) and, for example, \(2^\circ\).
No \(o(n)\) estimate is asserted for their full signed sum.

## 2. Expansion and the high denominators

We use the estimates and conventions of Note 51, restating the
changes needed to avoid losses from the number of classes.
Choose all gates independently. For (2) we may sum with any
complex phases \(\xi_{\mathfrak c}\) of modulus at most one,
by duality. All bounds will be independent of these choices.
Put \([j,k]=\operatorname{lcm}(j,k)\). For a class \((g,h,k)\)
expand its indicator as
\[
 \sum_{\substack{v\le Q,\ g\mid v\\h\mid t\mid n,\ k\mid u\mid n}}
  \mu(v/g)\mu(t/h)\mu(u/k)\,
          {\bf1}_{[v,t]\mid a}{\bf1}_{[v,u]\mid b}.               \tag{6}
\]
This is Möbius inversion of the three gcd tests. Call an
index \((g,h,k,v,t,u)\) an address and set
\(C=[v,t],\ C'=[v,u]\) at that address. Each single label is
incident to at most \(n^{o(1)}\) addresses on its own side:
on the left \(v\mid a,\ g\mid v\), and the choices of
\(h,t,k,u\) cost at most \(\tau(n)^4\); similarly on the right.

Here is the simultaneous version of the comparison step in
Note 51, Section 2. For the two endpoints of each ratio gate
use binary comparisons between clipped integers depending on
the left and right label separately. Fix the first differing
bit for each comparison. On each side sum over incident addresses
passing the separate tests, including the required bit values.
Multiply by independent fair signs indexed by the address and
the two preceding binary prefixes, using the **same** signs on
both sides. Put the phase and the coefficients of (6) on the
left. Averaging the product identifies both the address and
the prefixes. Each of the two multipliers has size \(n^{o(1)}\),
and there are only \(O(L^2)\) pairs of bit positions. Upper
endpoints can use reversed comparisons; missing endpoints
need no comparison. The procedure also works for a selected
subset of addresses. It transfers any bound for arbitrary
bounded separated label multipliers at cost \(n^{o(1)}\).

In particular the three mixed bounds used in Note 51, Section 8,
replace \(D^V\) by \(D^\Lambda\) at total cost
\(\lesssim n^{255/256}\). Prime powers of exponent at least
two and primes at most \(\sqrt n\) on either side can be
discarded at cost \(\lesssim n^{11/12}\) by the Parseval
argument there and in Section 2 of that note. This applies
to \(P\) as well, using the full circle. The remaining difference
\(P-D\) is the integral over \(W_n\) with the actual large
primes and their logarithmic weights.

Use the parameters
\[
         \lambda=1/150,\quad \kappa=1/120,\quad
         T=n^\kappa,\quad M=2^{\lfloor\kappa\log_2 n\rfloor}.
\]
The high denominators \(s/(s,n)\ge n^\lambda\) cost
\(\lesssim n^{1-\lambda/4}=n^{599/600}\). Indeed
Note 51, Sections 3–4, permits arbitrary separated label
weights of size \(n^{o(1)}\) here. In that proof the exceptional
common-divisor split at \(n^{1/60}\) is unchanged. For the
remaining components, (11) there follows with right side
\(O(n^{-\lambda})\), since its bound for the product after
division by \(r_0=s/(s,n)\) is \(O(r_0^{-1}+n^{-1/15})\).
The same interpolation and summation give the claimed exponent.
This is applied after simultaneous separation, not once per
address.

## 3. Low denominators: thin projections

The low set \(\mathcal D\) has at most \(\tau(n)n^\lambda\)
elements, and the union of its arcs has measure
\(\lesssim n^{1/3-1+\lambda}\). Work in one pair of label
dyads of lower ends \(A_0,B_0\), clipping by the label intervals.
For a single label put \(P_a(\theta)=\sum_{\sqrt n<p\le n/a}
(\log p)e(ap\theta)\), with primes in the sum. On the low arcs
at one denominator \(s\), Note 51, (13), says
\[
       \|P_a\|_{2,s}^2\lesssim n(a,s)/a^2 .                     \tag{7}
\]
Indeed after multiplying the frequency by \(a\) the distinct
arc centers have separation at least \(1/s\), multiplicity
at most \((a,s)\), and the Jacobian is \(1/a\).

Suppose that we have paired subsets of the two dyads, indexed
by addresses and possibly cells within each address. Suppose
each left subset has at most \(O(A_0/K)\) labels and each label
lies in at most \(n^{o(1)}\) of these subsets. Allow independent
multipliers of modulus \(n^{o(1)}\) for the labels of each
subset. The sum of the squared \(L^2\) norms of all its left
waves on the low arcs is
\[
 \lesssim \frac{A_0}{K}
       \sum_{s\in\mathcal D}\sum_{A_0\le a<2A_0}\frac{n(a,s)}{a^2}
                 \lesssim n^{1+\lambda}/K .                     \tag{8}
\]
This uses Cauchy on each subset and
\(\sum_{a<2A_0}(a,s)\le2A_0\tau(s)\). With the analogous
right assumption at \(K'\), the sum of absolute paired
integrals costs \(\lesssim n^{1+\lambda}/\sqrt{KK'}\).
The exact ratio tests can still be imposed by binary comparison
within each pair: the multipliers were independent on every
subset, and the number of comparison levels is polylogarithmic.

First discard the addresses with \(CC'>T^2\). Group \(C,C'\)
in dyads with lower ends \(K,K'\). The multiples of \(C\) in
the left dyad have count \(O(A_0/K)\) if nonempty, and likewise
on the right. The incidence condition holds by (6), and
\(KK'>T^2/4\). Thus (8) bounds this whole operation by
\(\lesssim n^{1+\lambda-\kappa}=n^{599/600}\).

On each remaining address apply the subdivision of Note 51,
Section 5, to the ratio test with \(M\) equal relative
subdivisions at the last level. There are \(O(M)\) accepted
rectangles and at most \(O(M)\) undecided cells. Each terminal
row or column meets \(O(1)\) undecided cells within that address:
the relevant straight boundaries \(b=ca\) have slopes comparable
to \(B_0/A_0\) when meeting the dyads. Exact endpoints are
allowed, using disjoint half-open subdivisions. For all the
undecided cells together use (8) at \(K=K'=M\), keeping
\(C\mid a,\ C'\mid b\) in the subsets. The bounded projection
multiplicity within each address combines with the incidence
bound over addresses. This gives the same error as above.

## 4. Resonance and exact diagonal support

We now have \(CC'\le T^2\), so \(v\le T\) and
\(C,C'\le T^2\). On each accepted rectangle, the left labels
have weight
\[
 \alpha(a){\bf1}_{C\mid a}
       =-\sum_{d\le U}\mu(d){\bf1}_{[d,C]\mid a}.
\]
After collecting equal lcms this is a divisor weight of length
at most \(UC\le n^{1/16+2\kappa}<n^{1/10}\) with coefficients
of size \(n^{o(1)}\). The bound follows since \(d\mid[d,C]\).
At a reduced fraction of denominator \(s\in\mathcal D\)
the resonance and the uniform error in Note 51, (14), are
\[
 \eta_{s,C}=-\sum_{\substack{d\le U\\s\mid[d,C]}}
                         \frac{\mu(d)}{[d,C]},\qquad
  |\eta_{s,C}|\lesssim\frac1{[s,C]},\qquad
  |\text{error}|\lesssim n^{13/16} C .                            \tag{9}
\]
The multiplier of \(\eta_{s,C}\) is the **unweighted-label**
wave \(T_I(\beta)\) of that note for the accepted interval;
its absolute integral in \(\beta\) is \(\lesssim n^{1/12}\).
Use the corresponding assertion with \(C'\) on the right.
There are \(\lesssim T\) retained addresses since \(v\le T\)
and \(g\mid v\). Therefore the error-error terms cost
\[
 \lesssim M T^3 n^{1/3-1+\lambda+13/8}
             \lesssim n^{599/600}.
\]
For the cross terms use \(s|\eta_{s,C}|\lesssim1\) and
\(C,C'\le T^2\). The cost is
\(\lesssim M T^3 n^{\lambda+13/16+1/12}\lesssim n^{599/600}\).

Write \(c_s(n)=\sum_{r\bmod s}^* e(nr/s)\). The scalar
coefficients in Note 51, (17), obey the joint estimate
\[
 \sum_{\rm retained\ addresses}|\eta_{s,C}\eta_{s,C'}|
       \lesssim\sum_{v\le T}[s,v]^{-2}\lesssim s^{-2}.           \tag{10}
\]
For the last inequality group by \((s,v)\) and sum inverse
squares. Thus their absolute sum after multiplication by
\(|c_s(n)|\) is \(\lesssim1\), with tail
\(\lesssim Y^{-1}\) over \(s>Y\). This uses
\(|c_s(n)|\le\sum_{d\mid s,\,d\mid n}d\) and summation over
multiples of \(d\).

For precision, the real-volume argument of Note 51, Section 7,
now runs in the following order.

* Within the low set discard \(s>n^{1/16}\) at total cost
  \(\lesssim Mn^{15/16}\) by (10), using full-period Parseval
  on each unweighted-label wave pair.
* On the retained denominators truncate the integral at
  \(|\beta|\le n^{-1+1/16}\), replace integer labels by real
  intervals and extend the resulting integral to the line.
  The three costs per rectangle before the scalar coefficient
  are \(\lesssim n^{15/16}, n^{3/4+2/16}, n^{15/16}\),
  respectively, as proved there. In the first bound the
  \(n^{3/4}\log n\) cross term from (15) there is absorbed.
  Thus (10) again suffices even with the factor \(M\).
  Fourier inversion gives the volume in (1) restricted to the
  accepted rectangle and primes above \(\sqrt n\).
* Restore the volume of the undecided cells, at cost
  \(\lesssim n/M\) by the linear ratio-strip bound there,
  and restore smaller primes at cost \(\lesssim n^{5/6}\).
  For each address these estimates are against the scalar
  coefficients; (10) controls their total. Sum the disjoint
  rectangles and dyads before extending the scalar sum to
  **all** \(s\). The missing denominators satisfy
  \(s\ge n^\lambda\), so extension costs
  \(\lesssim n^{1-\lambda}\), with no factor \(M\).

Consequently the retained expression for \(P-D\) is, up to
the claimed error, (6) with its pair of indicators replaced by
\(\mathcal G(\mathcal B)\) times
\[
 R(C,C')=\sum_{s\ge1}c_s(n)\eta_{s,C}\eta_{s,C'}
   =\operatorname{avg}_x\alpha(x)\alpha(n-x)
                        {\bf1}_{C\mid x}{\bf1}_{C'\mid n-x}.     \tag{11}
\]
The gates, class phases and Möbius coefficients of (6) are
understood, not an extra factor \(\alpha(a)\alpha(b)\).
The average is over a common period. The equality is the
ordinary congruence-density identity: for moduli \(j,j'\)
the numerator of the density over \(jj'\) is
\(\sum_{s\mid(j,j')}c_s(n)=(j,j'){\bf1}_{(j,j')\mid n}\).
The same identity defines \(R(C,C')\) for any addresses,
including larger ones. In particular it vanishes unless \(v\mid n\).

In (11) we may restore the omitted addresses \(CC'>T^2\)
and also extend \(v\le Q\) to all \(v\mid n\), dropping
\(v\nmid n\). Indeed the new addresses are \(n^{o(1)}\) in
number and satisfy \(CC'>T^2\). For any \(C\le n\),
the bound for \(\eta_{s,C}\) in (9) still holds by summing
over lcms, and
\[
  \sum_{s\le n^2} s|\eta_{s,C}|^2
   \lesssim \sum_{j\mid C}\frac{j}{C^2}
                            \sum_{m\le n^2}\frac1m
   \lesssim C^{-1}.
\]
Here \(j=(s,C)\), and \(s\le UC\) in the support. Thus by
Cauchy \(|R(C,C')|\lesssim(CC')^{-1/2}\), and restoration
costs \(\lesssim n/T\). Now every divisor test in (6) is
evaluated on \(x,n-x\) in the mean. **All three gcds equal
\((x,n)\)** there, even when this exceeds \(Q\). Möbius
inversion gives exactly \(M_{\mathfrak c}\) on the requested
classes. This proves (2).

The same gcd equality holds for \(ap+bl=n\) when \(p,l>Q\),
since \((a,n)=(a,bl)=(a,b)=(b,ap)=(b,n)\).
Terms with a smaller prime have combined absolute cost
\(\lesssim n^{2/3}\) by counting positions \(ap\) or
\(bl\le Q^2\) and using divisor bounds. This proves the
off-diagonal line in (3).

## 5. A total-variation bound for the signed means

Let \(F=L^{3/5}(\log L)^{-1/5}\). For all \(g\mid n\),
inverting \((x,n)=g\) gives
\[
 \mathcal R_g=\sum_{g\mid t\mid n}\mu(t/g)R(t,t).
\]
Indeed \(t\mid x\) and \(t\mid n-x\) are equivalent for
\(t\mid n\). We show
\[
                  \sum_{g\mid n}|\mathcal R_g|\ll e^{-cF}.       \tag{12}
\]
For \(t>T\) the estimate \(|R(t,t)|\lesssim1/t\)
already suffices. For \(t\le T\) the \(s>n^{1/32}\) terms
in (11), summed with multiplicity \(\tau(t)\), are negligible
by the same tail calculation as in (10), with \(t\) in place
of \(v\).

For \(s\le n^{1/32}\), let \(b\) be the product of the full
prime powers in \(s\) whose exponents exceed those in \(t\).
The condition \(s\mid[d,t]\) means \(b\mid d\). Unless \(b\)
is squarefree, \(\eta_{s,t}=0\); otherwise \((b,t)=1\)
and \(bt=[s,t]\). In the latter case
\[
 \eta_{s,t}=-\frac{\mu(b)}{bt}
      \sum_{e\mid t}\frac{\varphi(e)\mu(e)}e
        \sum_{\substack{j\le U/(be)\\(j,be)=1}}\frac{\mu(j)}j.
                                                                    \tag{13}
\]
Indeed put \(d=bm\), expand \((m,t)=\sum_{e\mid m,\,e\mid t}
\varphi(e)\), then write \(m=ej\).

The inner sum is \(O(e^{-cF})\) uniformly. We give the argument
since a divisor-bounded loss in this step would not suffice.
Its length is at least \(n^{1/50}\) eventually by
\(1/16-1/32-\kappa>1/50\). For any \(X\ge n^{1/100}\)
the ordinary sum \(\sum_{j\le X}\mu(j)/j\) is \(O(e^{-cF})\)
by the classical Korobov–Vinogradov Mertens bound [L] and
partial summation, using \(\sum_{j\ge1}\mu(j)/j=0\).
The latter identity also follows by convergence and taking
the right limit of \(1/\zeta(s)\) at one. To impose
coprimality to \(be\), convolve the ordinary Möbius function
with the indicator of integers supported on primes dividing
\(be\). This identity follows prime by prime. For such
multipliers \(r\le n^{1/100}\) use the ordinary bound after
dividing the length by \(r\); for larger ones use \(O(L)\).
At \(\theta_0=1/\log L\),
\[
  \prod_{p\mid be}(1-p^{-1+\theta_0})^{-1}
           \ll (\log L)^{O(1)}.
\]
Split at \(L^2\), using Mertens' prime reciprocal estimate below
the split and \(O(L)\) prime factors above. Thus the harmonic
tail in \(r\) gains \(\exp(-L/(100\log L))\) by Rankin.
This proves the assertion with a possibly smaller \(c>0\).

By (13) we have
\(|\eta_{s,t}|\ll \tau(t)e^{-cF}/[s,t]\). The remaining
absolute summation costs only logarithms. Indeed
\[
 \sum_{t\ge1}\frac{\tau(t)^3}{[s,t]^2}
        \ll\frac{\tau(s)^4}{s^2},\qquad
 \sum_{s\le n}\frac{\tau(s)^4}s\ll L^{16}.
\]
The first follows by grouping \(t=jm\) with \(j=(s,t)\)
and using \(\sum_m\tau(m)^3/m^2<\infty\); the second follows
from \(\tau^4\le\tau_{16}\). Use \(|c_s(n)|\le s\).
This proves (12) and, by (1)–(2), the second line of (3).

## 6. One marked-row estimate for all diagonal gates

It remains to estimate the physical sums in (4); (3) then
transfers their bounds. We specify how to use the earlier
marked-row theorem [P] simultaneously. In particular, applying
it separately for all \(g\mid n\) could cost more than any
power of \(L\).

Use the marking of Note 50, Section 3, with **no** omitted bands.
Fix \(0<\varepsilon<1\) small. The bands consist of primes
\(p\nmid n\) with
\[
 2^jL^{\varepsilon/8}<\log p\le 2^{j+1}L^{\varepsilon/8},\qquad
 0\le j<\lfloor(1/2-\varepsilon/4)\log_2 L\rfloor.
\]
A label is marked if it has prime factors in \(2k_0\) bands
whose indices are pairwise separated by at least three;
\(k_0\) is chosen as in Note 31, Sections 2 and 4. Discard
records with \(\min(p,l)\le2Q\) at cost \(\lesssim n^{2/3}\)
for the union. For the remaining primes \((a,b)=(a,n)=(b,n)\).
We claim that the union with at least one marked label costs
\(O(nL^{-10})\) after summing with arbitrary phases
\(\xi_g\) and arbitrary gates \(\mathcal B_g\). This uses a
single simultaneous application per cell of [P], not per gcd.

Here are details of the change to the complete-cell proof of
Note 31, Section 4. For the left-marked part, allow also an
optional unmarked condition on the right. After the same
selection of the first \(2k_0\) occupied separated bands,
average one prime witness in each and expand \(d\mid a,d\le U\).
Select \(k_0\) active witnesses of the same divisibility
status in \(d\), with product \(y\). As there write
\[
 a=yr,\quad q=rp,\quad d=y^\iota d_0,\quad
 b=smj,\quad v'=sjl,\quad e'=sm>U,\quad yq+mv'=n.
\]
Here \(\iota=0,1\) is the membership status; \(e'\) is the
complementary-range divisor in
\(\alpha(b)=\sum_{e'\mid b,\,e'>U}\mu(e')\). The smooth
part \(s\) of \(e'\) uses primes up to \(z=\exp(L^{3/4})\);
\(m\) has no such prime and is taken coprime to \(n\).
In particular \((y,n)=1\), throughout the **complete**
row as well as at original records. Thus
\[
                          g=(a,n)=(r,n) .                        \tag{14}
\]
The prime tests \(p,l>2Q\) are separate tests on the records.
The marked row of [P] sums over all active \(y\) in the
selected bands with the dyadic bump, and all these rough \(m\)
in their interval, with weights \(B(q)\mu(m)\beta(v')\).
It permits arbitrary such \(B,\beta\) with the squared-norm
and supremum bounds of Note 31, (8).

Fix the pattern, bump scale and small multiplicative cell in
\(q,r,d_0,m,v',s,j\) as in that proof. Attach to the cell
the **set of all** \(g\) for which it has an admissible witness
of class \(g^\circ\) in its assigned gate, outside the exceptional
sets and with nonzero bump. In the left record multiply by
\(\xi_{(r,n)}\) times membership in this set. This is a single
bounded record multiplier. It introduces no condition on \(y\)
or \(m\), does not increase the absolute record envelopes,
and does not call for one cell per gcd. The cases with right
marked and left unmarked use the reversed orientation and
the reflected ratio intervals.

For clarity, let \(D_0\) be the large fixed leakage parameter
of Note 31, Section 4.2, and \(\Delta=L^{-4D_0}\) the cell
log width. At a witness both positions \(x=ap,n-x=bl\)
are at least \(nL^{-D_0}\). In the same cell \(mv'=n-x\)
varies by a factor \(1+O(\Delta)\), so the logs of
\(a,b,d,e',b/a\) vary by \(O(\Delta L^{D_0})\) on solutions.
Use a witness of the **same** recorded \(g\) when checking the
gate. Both reconstructed labels are at most \(2Q\) and the
prime tests imply that (14) equals the exact gcd on all
such solutions. Each original record off the excluded sets
retains its own cell; every completed record off these sets
and the boundary strips satisfies its original gate.

The only new counting issue is the union of strips with
different endpoints for each \(g\). Put \(w_0=O(\Delta L^{D_0})\).
For a label endpoint at \(R_g\gg n^{1/4}\), the possible
multiples of \(g\) within relative width \(O(w_0)\) number
\(O(w_0R_g/g+1)\); each permits \(O(n/R_g)\) positions.
The sum over \(g\mid n\) is
\(O(nw_0 L^{o(1)}+n^{3/4+o(1)})\). For a log-ratio
endpoint, in a dyad pair the number of possible label pairs at
exact gcd \(g\) is \(O((A_0/g)(w_0 B_0/g+1))\) if nonempty.
Each admits \(O(ng/(A_0B_0))\) positions, giving the same
bound on summation by \(\sum_{g\mid n}1/g=L^{o(1)}\).
There are \(O(L^2)\) dyad pairs. The fixed divisor thresholds
are unchanged. These counts work with all conventions at ties.

The remaining exclusions and envelopes are precisely those
of Note 31, (9)–(10) and Section 4.3. In particular the
pointwise envelope is \(L^6\tau(x)^5\tau(n-x)^5\), with
squared sum \(\ll nL^{C_*}\) independent of \(k_0\);
take \(D_0>C_*+100\). The complete-cell coefficients obey
\(\sum_q|B(q)|^2\ll(n/Y_0)L^{65}\) for bump scale \(Y_0\),
and \(|\beta(v')|\le L^{2(2D_0+2)+2}\). With requested
saving \(1000(D_0+1)\) in the squared row estimate before
choosing \(k_0\), the \(O(L^{7(4D_0+1)+3})\) cells, scales
and patterns cost \(O(nL^{-10})\) in total as claimed.

## 7. Why a common prime improves the exponent

For a dyad of lower end \(A_0\) let \(R_{A_0}(g)\) be the
sum of \(|\alpha(a)|/a\) over the unmarked labels in it
divisible by \(g\). We use the following consequence of Note 50,
Section 4, with \(G=\exp((\log L)^3)\):
\[
 \begin{array}{ll}
 R_{A_0}(g)\ll \dfrac{\tau(g)}g L^{-1+O(\varepsilon)+o(1)}
       & (1<g\le G,\ P^-(g)\le L^{10}),\\[4pt]
 R_{A_0}(g)\ll \dfrac{\tau(g)}g L &(\text{all }g).
 \end{array}                                                       \tag{15}
\]
The first estimate is its tiny-prime argument, not the estimate
for unrestricted labels. Here \(P^-\) denotes least prime, with \(P^-(1)=\infty\).
To see the slight extension explicitly, split \(a=sm\) with
\(s\) supported on primes through the top band cutoff
\(\exp W,\ W\asymp L^{1/2-\varepsilon/8}\), and
\(P^-(m)>\exp W\). The smooth harmonic sum of \(\tau(s)/s\)
for \(g\mid s\) is
\(\ll \tau(g)L^{\varepsilon/4+o(1)}/g\) by Note 50, (9),
and \(s>n^{1/100}\) is negligible there. In the remaining
range pair the squarefree divisors with and without the prime
\(t=P^-(a)\le L^{10}\). For each divisor of \(s\) not
containing \(t\), this gives the absolute signed-window
estimate of Note 49, (2), on \(m\) with width
\(\log t\le10\log L\). In that estimate \(f(c)\le2\);
after division by the dyad length it is at most
\[
         L^{-2+o(1)}(L/W)^2=L^{-1+\varepsilon/4+o(1)}.
\]
This proves the first line of (15). The second follows from
the ordinary divisor bound summed over multiples.

For the double-unmarked contribution use the two-residue
sieve of Note 31, Section 3. On a fixed label pair of exact
gcd \(g\) the weighted prime count is zero unless \(g\mid n\),
and otherwise is \(\ll n g L^{o(1)}/(ab)\). Thus for each
\(g\mid n,\ g>1\), and any assigned dyad pair, its absolute
contribution is bounded by
\[
                       n L^{o(1)} g R_{A_0}(g)R_{B_0}(g).
\]
Only at this step is the exact gcd relaxed to divisibility.
We have
\[
 \begin{split}
 \sum_{g\mid n}\tau(g)^2/g&\le L^{o(1)},\\
 \sum_{\substack{g\mid n\\g>\exp(\theta(\log L)^2)}}\tau(g)^2/g
                   &\ll L^{-\theta+o(1)},\\
 \sum_{\substack{g\mid n\\P^+(g)>L^{1+\theta}}}\tau(g)^2/g
                   &\ll L^{-\theta+o(1)} .
 \end{split}                                                       \tag{16}
\]
For the first two use the Euler product as in Section 5,
with Rankin exponent \(1/\log L\) in the second.
For the third extract a prime above the threshold; the sum of
its possible reciprocals is at most \(O(L^{-\theta})\), since
\(n\) has \(O(L)\) prime factors. Set \(P^+(1)=1\).

Use the crude line of (15) for \(g>G\), whose sum of
\(\tau(g)^2/g\) is \(O_J(L^{-J})\) for all fixed \(J\)
by the same Rankin bound. Use it also for \(P^-(g)>L^{10}\)
with \(g>1\), which costs \(O(L^{-9+o(1)})\) in (16).
Use the sharp line on all other \(g>1\).
This proves the dyadic estimate after choosing \(\varepsilon\)
arbitrarily small before \(k_0\). Each \(g\) has only
\(O(L(1+w))\) relevant pairs of dyads, with no need to align
their locations across classes. Equations (15)–(16) and
the simultaneous marked estimate give (4), and give \(o(n)\)
on (5) by making the exponent loss smaller than \(\theta\).
This proves Theorem 2.

## Sources and scope

* [P] skayla2007,
  [balanced short-factor residual, PR 8794](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794),
  especially the theorem
  B22BalancedMarked.marked_row_pairing_verified in
  [ShortWindowScales.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1569-L1589).
  The determinant theorem, marking method and active-row
  strategy are upstream work. The original two tasks are
  distinguished in [PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933).
  [PR 7086](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7086)
  concerns a gcd involving an **arc denominator**, not this
  simultaneous screen on the two short labels.
* [L] E. S. Lee and N. Leong,
  [New explicit bounds for Mertens function and the reciprocal
  of the Riemann zeta-function](https://arxiv.org/pdf/2208.06141).
  Only the classical shape of the Mertens bound is used.
* Note 31, *Moving ratio windows in the B22 correlation*,
  Sections 2–4, SHA-256
  304a5c42c29ff034d97fdab073018644aa9926de287bf5e9bb3ca175322da70a.
  We use its marked argument, not its unmarked bound or
  spectrum theorem.
* Note 49, *Signed divisor windows on rough integers*, SHA-256
  fdbc415f6d903547d6124e20bf120306ceaaf0148ccb8735dd1e3b4dfb8f6cdd;
  Note 50, *Least-prime strata and a sharp absolute-mass
  obstruction in B22*, SHA-256
  fd905d8b6565f9ce0f784d940449946ad8185ceadfc6720a9ad6788b5de34c09.
* Note 51, *A pointwise bridge from the B22 deep arcs to
  lattice discrepancy*, SHA-256
  d105e4839429b4922852a462e15629c37f2cb44951233699cc19b8c097a86804,
  including its earlier separated mixed-term input for \(D^V\).
  Its pointwise comparison alone would not justify summing
  arbitrary gates over all the classes of this note.
* This is a paper argument. It does not assert a new full Lean
  verification, a solution of the separated residual, or a
  bound for every large even integer on the classical Goldbach
  error.

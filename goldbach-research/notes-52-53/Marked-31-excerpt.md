# Moving ratio windows in the B22 correlation: marked-row argument

This is an excerpt from the AI-assisted paper draft **Note 31**, 15 December 2026 UTC. Two separate AI mathematical reviews checked the original draft. No full Lean verification is asserted. The complete source had SHA-256 `304a5c42c29ff034d97fdab073018644aa9926de287bf5e9bb3ca175322da70a`. The notation and Theorem 1 below are from its Section 1. Sections 2–4 are verbatim (SHA-256 of the bytes starting at “## 2. Two earlier” through the end of this file: `a9aa246662a92d20027e67253ee48ee771330f1f307b95aa599d88f9b9cb46b0`). Later applications here use the marked row and its proof framework, not the separate large-values theorem or its external zero-free input. The fixed choice of ε in the original Note 31 unmarked bound is not needed for the marked-row application with a freely chosen fixed ε.

## Source keys

- [P] skayla2007, [balanced short-factor residual](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794), head `0289fff902091c3fd642b3aa24edab05cd260261`. The centered result and proof mechanism there predate the excerpt.
- [U] [GaussEnergy.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/GaussEnergy.lean#L848-L853), `actual_unmarked_short_mass`.
- [M] [ShortWindowScales.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1569-L1589), `B22BalancedMarked.marked_row_pairing_verified`. These are external inputs. No upstream implementation is copied.

## 1. Results

Let \(n\) be a positive integer tending to infinity, \(X=\log n\)
and \(\ell=1+X\). Put
\[
 U=\lfloor n^{1/16}\rfloor,\quad Q=\lfloor n^{1/3}\rfloor,\quad
 \alpha(a)=-\sum_{d\mid a,\ d\le U}\mu(d).
\]
The labels satisfy \(n^{1/4}<a,b\le Q\). For **any** bounded interval
\(I\) on the real line, either endpoint included or excluded,
let \(P_I(n)\) be the physical sum
\[
       \sum_{\substack{ap+bl=n,\ p,l>U\ {\rm prime}\\
                              \log(b/a)\in I}}
                      \alpha(a)\alpha(b)\log p\log l.           \tag{1}
\]
The label conditions are understood. Write \(P_I(n;A,B)\) when
we impose in addition \(a\in A,\ b\in B\) for real intervals \(A,B\).
All choices of intervals may depend on the target.

Here are the corresponding deep-arc sums in the original normalization.
Set \(e(t)=\exp(2\pi i t)\), \(\gamma=256Q\lfloor\log_2(n+2)\rfloor^2/n\),
and define
\[
 W_n=\bigcup_{q\le Q}\bigcup_{r\bmod q}^{*}
   \{\theta\in\mathbb R/\mathbb Z:\|\theta-r/q\|\le\gamma/q\},
 \qquad H_n(t)=\int_{(\mathbb R/\mathbb Z)\setminus W_n}e(t\theta)\,d\theta .
\]
The star means reduced residues; use distance to the nearest integer
and probability measure on the circle. For \(R=\Lambda,V\) put
\[
 D_I^R(n)=
 \sum_{\substack{k,l>U,\ ak,bl\le n\\\log(b/a)\in I}}
   \alpha(a)\alpha(b)R(a,k)R(b,l)H_n(ak+bl-n),                    \tag{2}
\]
retaining the same label conditions and including offset zero. The
weights are the von Mangoldt function \(\Lambda(a,k)=\Lambda(k)\)
and
\[
     V(a,k)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(k),\qquad
     d_a=\left\lfloor\sqrt{U\lfloor n^{111/256}\rfloor/a}\right\rfloor,
\]
with Dirichlet convolution and strict truncation. The original
\(F,\mathcal V\) are the respective sums for
\(|\log(b/a)|>\ell^{3/50}\), a union of two windows after cutting
off beyond the possible ratios. The original \(B\) is the
von Mangoldt sum for the complementary closed interval.

**Theorem 1 (individual even targets).** Uniformly on sufficiently
large even \(n\), if each of \(A,B\) lies in one dyad
\([2^i,2^{i+1})\), not necessarily the same one, then
\[
                 |P_I(n;A,B)|\ll n\ell^{-27/25+o(1)}.             \tag{3}
\]
Consequently
\[
  |P_I(n)|+|D_I^\Lambda(n)|+|D_I^V(n)|
                    \ll n(1+|I|)\ell^{-2/25+o(1)}.              \tag{4}
\]
Here \(|I|\) is length and \(\ell^{o(1)}\) permits any fixed positive
exponent loss, uniformly in the intervals. Thus any translates of
windows of length at most \(\ell^\eta\), fixed \(\eta<2/25\),
give \(o(n)\), even far into a separated region. In particular
\(B(n)\ll n\ell^{-1/50+o(1)}\). The qualitative centered conclusion
\(B=o(n)\) was already obtained in [P]. The local estimate (3) is
stated for the physical sum, not an arbitrary label truncation of (2).

## 2. Two earlier inputs from the balanced problem

We specify the exact parts used from [P]. Use \(\epsilon\in(0,1)\),
\(z=\exp(X^{3/4})\), \(T=\exp(X^{\epsilon/8})\), and indices
\[
  0\le j<\left\lfloor(1/2-\epsilon/4)\log X/\log 2\right\rfloor .
\]
A band \(j\) consists of primes \(t\nmid n\) satisfying
\[
               2^j X^{\epsilon/8}<\log t\le 2^{j+1} X^{\epsilon/8}.
\]
It is occupied by \(a\) when such a prime divides \(a\). Call \(a\)
marked if there are \(2k\) occupied indices with pairwise differences
at least 3 in absolute value. Otherwise it is unmarked.

* **Unmarked mass [P, U].** There is a fixed \(\epsilon\in(0,1)\)
  such that, for every fixed \(k\), all sufficiently large \(n\)
  and all dyads \(i\) and \(1\le g\le n^{1/100}\),
\[
 R_i(g):=\sum_{\substack{a\ {\rm unmarked},\ g\mid a\\
                     2^i\le a<2^{i+1}}}
          \frac{|\alpha(a)|}{a}
    \ll_k \frac{\tau(g)}{g}\ell^{-27/50}.                       \tag{7}
\]
  The original label limits are in force; \(\tau\) counts divisors.
  Fix this \(\epsilon\) throughout.

* **Marked row [P, M].** For any fixed \(C_\beta,A_0>0\) there is a
  fixed \(k\ge1\) as follows. Take any \(k\) indices separated by
  at least 3. Let \(y\) run over products of one prime from each of
  these bands, with \(Y_0\le y\le4Y_0\). Let \(m\) be coprime to \(n\)
  and have no prime factor at most \(z\). For all sufficiently large
  even \(n\) and integral parameters with
\[
\begin{gathered}
 M,V_0\ge n^{1/100},\quad
 M\le M_1\le M_2\le2M,\quad V_0\le V_1\le V_2\le2V_0,\\
 M_2V_2<n\le Y_0 M V_0,\qquad
 T/4\le Y_0\le\exp(2X^{1/2-\epsilon/8}),\quad Y_0\ge1,
\end{gathered}
\]
  if \(|\beta(v)|\le X^{C_\beta}\) and
  \(\sum_{1\le q\le n}|B_0(q)|^2\le K(n/Y_0)X^{J_0}\), \(K\ge0\),
  then
\[
 \left|\sum_{\substack{yq+mv=n,\ 1\le q\le n\\
              M_1<m\le M_2,\ V_1<v\le V_2}}
 B_0(q)\mu(m)\beta(v)\psi(y/Y_0)\right|^2
           \ll K n^2 X^{J_0-A_0}.                              \tag{8}
\]
  Here \(\psi(u)=s(u-1)-s(u/2-1)\), with \(s\) the real smooth
  transition of Mathlib, zero below 0 and one above 1. It is
  nonnegative, vanishes off \((1,4)\), and telescoping gives
  \(\sum_{Y_0=1,2,4,\ldots}\psi(y/Y_0)=1\) for \(y\ge2\).
  The row has no extra restriction on \(y\) or \(m\).

The use of occupied bands, the marked-row method, and separating
the active primes by smooth weights and small multiplicative cells
are inherited from [P]. We give the argument with the additional
endpoints because uniformity in them is important below.

## 3. Both labels unmarked

Here even an arbitrary subcollection of label pairs is allowed.
For fixed labels let \(g=(a,b)\); a solution requires \(g\mid n\).
With \(Z=ng/(ab)\ge n^{1/3}\), the solutions in positive integers
to \(ap+bl=n\) form an arithmetic line segment parametrized by
consecutive integers of length at most \(Z+1\), with steps \(b/g,-a/g\).
We claim that the sum of \(\log p\log l\) along the prime part in
(1) is \(\ll Z\ell^{o(1)}\), uniformly.

Indeed let \(r=2\lceil50\log\ell\rceil\), \(w=n^{1/(100r)}\).
For each prime \(t\le w\), \(t\nmid 2abn\), exactly two distinct
residues of the parameter give divisibility of \(p\) or \(l\) by
\(t\). Neither is allowed since \(p,l>U>w\). Even Bonferroni
truncation at \(r\) and the Chinese remainder theorem give total
rounding error at most \(\sum_{j\le r}\binom{\pi(w)}j2^j
\le(r+1)(2w)^r=n^{1/100+o(1)}\). The excess of the truncated
density above the product is at most
\[
       \frac{(2\sum_{t\le w,\ t\ {\rm prime}}1/t)^{r+1}}{(r+1)!}
                                     \ll\ell^{-10}
\]
by Mertens' estimate and the factorial lower bound. The product
over permitted primes of \(1-2/t\) is at most
\((\log w)^{-2}\ell^{o(1)}\) up to an absolute factor: use
\(1-2/t\le(1-1/t)^2\) and
\(\sum_{t\mid 2abn,\ t\ {\rm prime}}1/t=O(\log\log\ell)\)
by splitting at \(\ell^2\). Since \(\log w=X/(100r)\), the
two logarithmic weights are absorbed as claimed.

Thus for dyads \(i,j\) the absolute contribution is bounded by
\[
                  n\ell^{o(1)}\sum_{g\mid n}gR_i(g)R_j(g).
\]
Here the exact gcd condition was only relaxed after requiring
\(g\mid n\). For \(g\le n^{1/100}\) use (7) and
\(\sum_{g\mid n}\tau(g)^2/g\le\prod_{t\mid n,\ t\ {\rm prime}}
(1+O(1/t))=\ell^{o(1)}\). For larger \(g\), direct summation
gives \(R_i(g)\ll n^{o(1)}/g\); there are \(n^{o(1)}\) divisors.
This proves the bound of (3) on the double-unmarked part.

## 4. The marked part with arbitrary endpoints

We bound the left-marked contribution by \(O(nX^{-10})\), with
or without an unmarked condition on the opposite label. This and
the reversed case with \(-I\) suffice without double counting.
We describe the conversion to (8) and all losses. Write \(x=ap\)
and \(n-x=bl\).

### 4.1. Records on the two sides

For a marked \(a\), choose the lexicographically first admissible
set of \(2k\) occupied indices. In each, average over a choice of
one prime divisor of \(a\) in that band, dividing by the number
of distinct choices in each band. Expand the signed divisor
\(d\mid a,\ d\le U\) in \(\alpha(a)\). Classify the chosen primes
according to divisibility into \(d\). If at least \(k\) divide
\(d\), take the first \(k\) of these in increasing band order as
active and put \(\lambda=1\); otherwise take the first \(k\)
not dividing \(d\) and put \(\lambda=0\). Write
\[
                 a=yr,\quad d=y^\lambda d_0,\quad q=rp,
\]
where \(y\) is the product of the active primes, so \(x=yq\).
For now exclude \(x\) divisible by the square of a prime \(>T\).
Then \(d_0\mid r\) and the divisor sign is
\(-(-1)^{k\lambda}\mu(d_0)\).

Fix the chosen indices and the full list of divisibility statuses;
there are \(O_k((1+\log X)^{2k}2^{2k})\le X\) such patterns
eventually. All non-numerical label tests can now be recorded
without using the active primes themselves. The occupied indices
are those for \(r\) together with the active indices. Test
lexicographic priority on this union. The divisor counts in the
averaging denominator are those for \(r\) plus 1 in an active
band, and those for \(r\) in an inactive band. Choose each inactive
witness from the prime divisors of \(r\) in its band and enforce
its status by divisibility into \(d_0\). The test that \(p=q/r>U\)
is prime uses only the left record. In the separated expression
do not enforce the square exclusion or any further coprimality
between \(y\) and \(r\); discrepancies of this origin require
a square as above. Each active product represents a unique choice
since the bands are disjoint.

For the other label use \(\alpha(b)=\sum_{e\mid b,\ e>U}\mu(e)\),
since \(b>1\). Write \(e=sm\), with \(s\) composed of primes at most
\(z\), and \(m\) having no prime factor at most \(z\). Then
\[
                b=smj,\qquad v=sjl,\qquad yq+mv=n .
\]
The sign splits as \(\mu(s)\mu(m)\). Restrict \(s\le n^{1/100}\)
and \((m,n)=1\), accounting for the errors below. The optional
unmarked condition on \(b\) uses only \(sj\), since the band primes
are below \(z\). The prime test on \(l=v/(sj)>U\) is part of the
right record. The weights \(\log p,\log l\) go on the respective
records. The numerical tests left to impose are the cuts on
\(a,b,d,e\) and the two endpoints of \(I\).

### 4.2. A common envelope and thin strips

We will compare the original expansion with complete separated
cells, not apply (8) to a sum with exceptional positions deleted.
For a given \(x\), the sum of absolute multiplicities and weights
on either side of that comparison is bounded by
\[
           E(x)=X^6\tau(x)^5\tau(n-x)^5,\qquad
               \sum_{0<x<n}E(x)^2\ll n X^{C_*}.                \tag{9}
\]
The constant \(C_*\) can be absolute, independent of \(k\).
For fixed pattern, \(y\mid x,\ r\mid q=x/y,\ d_0\mid r\),
and the product of the inactive witnesses divides \(r\) and
determines them uniquely. On the other side \(m\mid n-x,\ s\mid v\)
and \(j\mid v/s\). The two logarithms cost at most \(X^2\);
there are at most \(X\) patterns eventually, at most \(O(X)\)
dyadic scales \(Y_0\), and each record has unique cell indices.
The estimates also hold for the original expansion on square
positions by counting instead the product of all chosen witnesses
dividing \(a\), and \(a,d\) themselves. For the moment estimate
apply Cauchy and the elementary fixed divisor moments
\(\sum_{u\le n}\tau(u)^t\ll_t n\ell^{2^t-1}\), from
\(\tau^t\le \tau_{2^t}\) for integer \(t\) and harmonic summation.

Take \(D>C_*+100\), \(B_*=2D+2\), and \(\delta=X^{-4D}\).
Any set of \(O(nX^{-D})\) positions costs \(O(nX^{-10})\)
by (9). This handles all of:

* \(x\) or \(n-x\) less than \(nX^{-D}\);
* prime squares \(t^2\mid x,\ t>T\), by summing \(n/t^2\);
* a factor in common between \(m\) and \(n\), costing at most
  \(n\sum_{t\mid n,\ t>z,\ t\ {\rm prime}}1/t\) positions;
* a smooth divisor \(s>n^{1/100}\) of \(n-x\). Indeed, with
  \(\theta=1/\log z\), the sum of \(1/s\) over such smooth
  integers is bounded by
  \(n^{-\theta/100}\prod_{t\le z,\ t\ {\rm prime}}
  (1-t^{-1+\theta})^{-1}\ll \exp(-X^{1/4}/100) X^{O(1)}\),
  since \(t^\theta\le e\) and Mertens' estimate applies;
* \(\tau(n-x)>X^{B_*}\), by the first divisor moment.
  We may consequently cap the right record by requiring
  \(\tau(v)\le X^{B_*}\), without imposing any cap involving
  \(n-x\) in (8).

We also need a uniform boundary estimate. A divisor threshold
at \(R\gg n^{1/16}\) blurred by relative width \(w\le1/2\)
affects \(O(nw+n/R)\) positions, by summing the counts of
multiples of integers near \(R\). This applies to labels and
divisor cutoffs on either side. For a ratio threshold \(t>0\),
use \(|\log(b/a)-\log t|\le w\). Within dyads of lower ends
\(A_1,B_1\gg n^{1/4}\), with \(a,b\ll n^{1/3}\), let
\(g=(a,b)\mid n\). The number of candidate pairs of multiples
of \(g\le2\min(A_1,B_1)\) is
\(\ll(A_1/g)(wB_1/g+1)\): for each \(a\) the possible \(b\)'s
lie in an interval of length \(O(wB_1)\) if nonempty.
For a pair of exact gcd \(g\), the number of positions is
\(\le1+ng/(ab)\ll ng/(A_1B_1)\). Thus the total in these dyads is
\[
    \ll n w\sum_{g\mid n}1/g+n\tau(n)/B_1
                      \ll n w\ell^{o(1)}+n^{3/4+o(1)}.          \tag{10}
\]
This is uniform also for very small slopes and equality at an
endpoint. Width \(O(\delta X^D)\) here or at the other cuts is
more than sufficient, even after \(O(X^2)\) dyad pairs.

### 4.3. Complete cells and application of the row bound

Insert the partition by \(\psi(y/Y_0)\). The band bounds give
\(T<y\le\exp(2X^{1/2-\epsilon/8})\) by summing the geometric
progression of upper bounds for \(\log t\). Thus relevant dyadic
\(Y_0\)'s satisfy (8). Split **only**
\[
                         q,\ r,\ d_0,\ m,\ v,\ s,\ j
\]
into disjoint logarithmic cells of width \(\delta\) over \([1,n]\);
use left-open, right-closed intervals and include 1 by extending
the first cell. For a fixed pattern and \(Y_0\), keep a cell if
it contains an actual admissible record off the exceptional sets
above, with nonzero bump. Retain the **whole** separated expression
on that cell: use the record rules of Section 4.1 and the cap on
\(\tau(v)\), not the coupled numerical tests on \(a,b,d,e,b/a\).
This selection rule is only an existence criterion on cells.

For a retained cell, \(mv=n-x\) varies by a factor \(1+O(\delta)\).
At a witness both \(x,n-x\ge nX^{-D}\), so on solutions throughout
the cell \(\log y=\log(n-mv)-\log q\) varies by \(O(\delta X^D)\).
The same holds for the logs of \(a,b,d,e,b/a\). Hence the changes
in all numerical tests are confined to the strips just estimated.
The label endpoints in use can first be intersected with the
original label range, so even shortened dyads have large endpoints.
Outside the exceptional sets and these strips, the expansions
agree: every original nonzero record retains its cell, and every
separated record satisfies the numerical tests and reconstructs
its original witnesses and statuses. Terms on the discarded sets
are bounded for both expressions by (9). In particular we never
ask the row theorem to preserve the square or bulk exclusions.

For \(m,v\), take \(M=M_1,V_0=V_1\) to be the integer lower
endpoints after flooring, and \(M_2,V_2\) the floored upper
endpoints. At a witness,
\[
 m>U/s\gg n^{1/16-1/100},\qquad
 v=(n-x)/m\ge n^{2/3}X^{-D},
\]
since \(m\le b\). Thus the lower bounds and factor-two ranges
in (8) hold. Also \(M_2V_2<n\) by the bulk margin, and
\(Y_0 M V_0\gg T nX^{-D}\ge n\) eventually, using the lower
bulk margin for \(mv\) and allowing harmless rounding.

Collect the left records for each \(q\) into \(B_0(q)\), with
\(q\le n/Y_0\) automatic on the bump support, and put the
right records except \(\mu(m)\) into \(\beta(v)\). For this
fixed pattern and cell,
\[
 \begin{split}
 |B_0(q)|&\le X\tau(q)^3,\qquad
      \sum_q|B_0(q)|^2\ll (n/Y_0)X^{65},\\
 |\beta(v)|&\le X\tau(v)^2{\bf1}_{\tau(v)\le X^{B_*}}
                      \le X^{2B_*+2}.
 \end{split}
\]
The three left divisor choices are \(r,d_0\) and the inactive
product. No restriction on the active primes other than (8)
remains. The number of cells, patterns and dyadic scales is
\(O(X^{7(4D+1)+3})\). Choose \(C_\beta=2B_*+2\) and for instance
\(A_0=1000(D+1)\) in (8), **before** selecting \(k\). All
envelope exponents above were independent of \(k\). Taking
square roots and summing proves the claimed marked bound, which
with Section 3 establishes (3).


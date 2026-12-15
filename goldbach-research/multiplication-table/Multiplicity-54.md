# The information in an integer product: multiplicity, entropy and a rough-table transition

**Research note 54.** 15 December 2026 UTC. AI-assisted paper draft.

Choose a position uniformly in a fixed-dimensional multiplication
table. How many positions give the same answer? We show that, up
to an error with exponential tails, the logarithm of this number
is determined just by the number of prime factors of the answer.
This remains true with a moving lower prime cutoff, through the
transition to recovery of the factors up to permutation. We obtain
a Gaussian profile and a leading term for the number of distinct
products on that scale. In the ordinary two-dimensional table the
mean information lost is
\((2\log 2-1)\log\log N+O(1)\) nats.
The proof counts collisions using bipartite graphs and changes a
multiplicative weight at the largest scale carrying a cycle.

## 1. Statements

All logarithms are natural. Fix an integer \(k\ge2\) and constants
\(0<c,\epsilon<1\). Use real side lengths and a roughness bound
satisfying
\[
 L=\max_i\log N_i\longrightarrow\infty,\quad
 cL\le\log N_i\le L,\quad z\ge1,\quad
 W=\max(1,\log z)\le L^{1-\epsilon}.
 \tag{1}
\]
Let \(\mathcal A_i=\{1\le a\le N_i:P^-(a)>z\}\), where
\(P^-\) is least prime factor and \(P^-(1)=\infty\). Choose
\(\mathbf a=(a_1,\ldots,a_k)\) uniformly from
\(\mathcal A=\prod_i\mathcal A_i\). Set
\[
 m=\prod_i a_i,\qquad
 M(m)=\#\{\mathbf b\in\mathcal A:\prod_j b_j=m\},\qquad
 Y(m)=(\log k)\Omega(m)-(k-1)\log L .
\]
Here \(\Omega\) counts prime factors with multiplicity. Let
\(M_*(\mathbf a)\) count the representations \(\mathbf b\)
that are not permutations of \(\mathbf a\). The sample is a
uniform **tuple**, not a uniform distinct product. Write
\(x_+=\max(x,0)\). All constants below can depend on
\(k,c,\epsilon\).

**Theorem 1.** There are constants \(C,\delta>0\) such that for
every \(t\ge0\)
\[
 \mathbb P\big(|\log M(m)-Y(m)_+|>t\big)\le C e^{-\delta t},
 \qquad
 \mathbb P\big(M_*(\mathbf a)>0,\ Y(m)\le-t\big)
             \le C e^{-\delta t}.
 \tag{2}
\]
In particular the conditional entropy of the tuple given its
product is
\[
 H(\mathbf a\mid m)=\mathbb E\,Y(m)_++O(1).
 \tag{3}
\]
For \(z=1\), this is
\[
        (k\log k-k+1)\log L+O(1).
 \tag{4}
\]
The conditional distribution on the ordered representations is
uniform, so the left side of (3) equals \(\mathbb E\log M(m)\).

**Corollary 2.** Write
\[
 B=\log(L/W),\quad \sigma=(\log k)\sqrt{kB},\qquad
 h=\frac{(k-1)\log L-kB\log k}{\sigma}.
\]
If \(h\to h_0\in\mathbb R\), then with \(G\) a standard normal
variable
\[
             \frac{\log M(m)}{\sigma}\ \Longrightarrow\
                                  (G-h_0)_+ .
 \tag{5}
\]
For \(h\to-\infty\), in particular in the ordinary table, the
variable \((\log M(m)+h\sigma)/\sigma\) tends in distribution to
\(G\). Throughout (1), with \(\Phi\) the standard normal cdf,
\[
        \mathbb P(M_*(\mathbf a)=0)=\Phi(h)+o(1).
 \tag{6}
\]
Sort the side lengths as \(N_1\le\cdots\le N_k\) and put
\[
 V=\operatorname{vol}\{0<x_1\le\cdots\le x_k,\ x_i\le N_i\},
 \qquad \pi_z=\prod_{p\le z}(1-1/p).
\]
The number \(D\) of distinct entries satisfies
\[
                  D=\pi_z^k V\,(\Phi(h)+o(1)).
 \tag{7}
\]
In particular, for equal sides \(N\), put \(L=\log N\) and
\(\alpha_k=1-(k-1)/(k\log k)\). If
\[
       \log W=\alpha_k\log L+u\sqrt{\log L}
                      +o(\sqrt{\log L}),\qquad u\in\mathbb R,
\]
then
\[
 D\sim\frac{1}{k!}\left(\frac{e^{-\gamma}N}{W}\right)^k
                \Phi\left(\frac{ku}{\sqrt{(k-1)/\log k}}\right),
 \tag{8}
\]
where \(\gamma\) is Euler's constant. At \(u=0\) the proportion
relative to unordered tuples tends to \(1/2\). Formula (7) is
additive on that scale: it is **not** an asymptotic equivalent
when \(\Phi(h)\to0\). In particular we do not deduce a leading
constant for the classical unrestricted count of distinct entries.

The same conclusions about multiplicity, entropy and recovery
hold when each coordinate is restricted to a fixed-proportion
subinterval of its side, meaning an interval in \((0,N_i]\) of
length at least a fixed positive multiple of \(N_i\). Constants
may then depend on that multiple. In (7) one replaces \(V\) by
the volume of the image of the real box under coordinate sorting.

## 2. Elementary estimates and the easy direction

To work with completely multiplicative weights, initially replace
\(\Omega(d)\) by
\[
        \nu(d)=\sum_{p>k^4}v_p(d),\qquad
        Y_0(m)=(\log k)\nu(m)-(k-1)\log L .
\]
We use the following estimates. All the prime estimates required
are Chebyshev's upper bound and Mertens' theorems.

First, for \(x\) with \(\log x\asymp L\) and any fixed \(A>0\),
\[
        \#\{n\le x:P^-(n)>z\}
                  =x\pi_z+O_A(x L^{-A}),\qquad \pi_z\asymp1/W.
 \tag{9}
\]
Indeed truncate inclusion-exclusion on the primes up to \(z\)
at two consecutive levels near \(\lfloor(\log L)^2\rfloor\).
The product tails past these levels are bounded using
\((\sum_{p\le z}1/p)^j/j!\) and the sum of rounding errors is
at most \(\exp(O((1+\log z)(\log L)^2))=\exp(o(L))\).
In particular, with \(X=\prod_iN_i\),
\(|\mathcal A|\asymp X/W^k\). This comparability persists for
the stated subintervals, by subtracting endpoints, bounding a
very small endpoint trivially if necessary.

Let \(f\) be nonnegative completely multiplicative, zero on
primes up to \(z\), equal to 1 on the remaining primes up to
\(k^4\), and at most \(k\) on the others. Uniformly for \(x\ge2\),
\[
 \sum_{d\le x} f(d)\ll \frac{x}{\log x}
                \exp\left(\sum_{p\le x}\frac{f(p)}p\right).
 \tag{10}
\]
Indeed \(\sum_{q\le x}\Lambda(q)f(q)\ll x\) by Chebyshev:
among \(p^j\le x,\ j\ge2\), one has \(f(p)^j\le x^{1/4}\)
for \(p>k^4\); the remaining finitely many bases have weights
at most one. Hence
\(\sum_{d\le x}f(d)\log d\ll x\sum_{e\le x}f(e)/e\)
by the divisor identity for \(\log d\). On \(d\le\sqrt x\)
use \(\sqrt x\sum f(e)/e\) for the unweighted-in-log sum.
The Euler product proves (10), since the higher prime-power
terms in its logarithm are bounded in terms of \(k\).

For \(0<u\le k\), applying (10) with \(u^{\nu(d)}\) on
rough integers of size at most \(x\), \(\log x\asymp L\), gives
\[
      \sum_{d\le x,\ P^-(d)>z} u^{\nu(d)}
          \ll \frac{x}{W}(L/W)^{u-1}.
 \tag{11}
\]
An exponential moment of \(\Omega(a_i)-\nu(a_i)\) is bounded:
split off the part supported on the fixed primes \(p\le k^4\).
For this it suffices to treat \(z\le k^4\), when (9) and the
ordinary divisibility bound give the convergent upper bound
\(O_k(\prod_{p\le k^4}(1-e^s/p)^{-1})\) for fixed
\(0<s<\log2\).

The lower tail of \(\log M\) is now immediate. Summing over
the distinct products first, (11) yields
\[
 \mathbb E\frac{k^{\nu(m)}}{L^{k-1}M(m)}
  \le\frac{1}{|\mathcal A|L^{k-1}}
          \sum_{d\le X,\ P^-(d)>z}k^{\nu(d)}\ll1.
 \tag{12}
\]
Use Markov's inequality and \(M\ge1\). The main task is the
opposite direction and the exclusion of nonpermutation ties.

## 3. A graph estimate for two factorizations

For any equality
\(\prod_{i=1}^r a_i=\prod_{j=1}^s b_j\), \(1\le r,s\le k\),
take integers \(d_{ij}\ge1\) with row products \(a_i\) and
column products \(b_j\). Such arrays exist by distributing
the copies of each prime separately from rows to columns.
All their entries are rough when the factors are. Join row
\(i\) to column \(j\) just if \(d_{ij}>1\). Counting all arrays
can overcount equalities, which is harmless in upper bounds.

Work first with a connected support graph on the \(r+s\)
vertices, no isolated vertices. Assume each row and column
product has logarithm prescribed to an interval of length 1
between \(cL/3\) and \(2L\). Let \(X_0\) be the product of the
upper endpoints for the row products themselves. For each
edge \(e\) put \(l_e=1+\lfloor\log d_e\rfloor\) and let
\(T_e\) be the least element of
\(\{W,2W,4W,\ldots\}\) not smaller than \(l_e\).
We have \(W\le l_e\le T_e\le 4L\) and \(T_e/2<l_e\).
Suppose first the weight is \(s^{-\nu(\prod a_i)}\).
For each integer bin \(l_e\), (10) gives the bound
\[
     \sum_{\substack{d_e>1,\ P^-(d_e)>z\\
                   1+\lfloor\log d_e\rfloor=l_e}}s^{-\nu(d_e)}
          \ll \frac{\exp(l_e)}{T_e}
                                  (T_e/W)^{1/s}.
 \tag{13}
\]
This follows by Mertens at \(x=\exp(l_e)\), also for the first
bin. For the alternative weight
\(s^{-\nu_{\le V_0}(\prod a_i)}\), where \(V_0\ge W\) and
the subscript counts primes with \(\log p\le V_0\), the
right side is replaced by
\[
        \frac{\exp(l_e)}{T_e}
           \left(\frac{\min(T_e,V_0)}W\right)^{1/s}
                          \max(1,T_e/V_0)
 \tag{14}
\]
up to a constant.

Fix all the \(T_e\). Choose a maximum spanning tree \(T\)
by adding edges in decreasing order of \(T_e\), omitting
edges creating a cycle. The number of possible vectors of
integer bins \(l_e\) is \(O_k(\prod_{e\notin T}T_e)\).
Indeed, fix those off the tree. Each row or column sum of bins
is specified up to \(O_k(1)\), so successively removing a leaf
gives \(O_k(1)\) choices at each step. Also
\(\exp(\sum l_e)\ll_k X_0\). Using (13), the total weight at
these scales is bounded by a constant times
\[
      X_0 W^{-(r+s-1)}
       \exp\left\{-\int_W^{4L}
          \left(\operatorname{rk} E_v-|E_v|/s\right)\frac{dv}{v}
            \right\}.
 \tag{15}
\]
Here \(E_v=\{e:T_e\ge v\}\), and rank is the number of vertices
minus the number of connected components, including isolated
vertices. Indeed the chosen tree contains exactly
\(\operatorname{rk}E_v\) edges of \(E_v\); take logarithms of
the factors in (13) and the bin count. For (14), replace
\(|E_v|/s\) by \(|E_v|\) above \(V_0\).

For \(v\le c_0 L\) with \(c_0>0\) sufficiently small in terms
of \(c,k\), no vertex is isolated, by the product ranges. If
there are \(b\) components, with row and column sizes
\(r_i,s_i\ge1\), then
\[
 |E_v|\le\sum_{i=1}^b r_i s_i
       \le (r-b+1)(s-b+1)+b-1\le s(r-b+1).
\]
Indeed subtract 1 from each size and bound the sum of products
by the product of sums. Hence
\[
          \operatorname{rk}E_v-|E_v|/s\ \ge\ s-1 .
 \tag{16}
\]
When \(r=s=k\), equality is possible only for the complete
bipartite graph or a perfect matching: for \(1<b<k\) the
last inequality on the edge count is strict.
The range \(v>c_0L\) always changes our estimates by at most a
constant factor. Thus summing (15) over scales costs at most
\[
           O_k\left(X_0 W^{-r} L^{-(s-1)}
                                     (1+\log L)^{k^2}\right)
 \tag{17}
\]
with constants also depending on \(c\).

## 4. Removing the logarithmic loss for connected collisions

Suppose \(r=s=k\). Define the cycle scale of the support by
\[
        V_0=\max\big(\{W\}\cup
                   \{\min_{e\in C} T_e:C\text{ a cycle}\}\big).
\]
Then \(E_v\) is a forest above \(V_0\); below \(V_0\) and
above \(W\) it contains a cycle. Give an array weight
\(k^{-\nu_{\le V_0}(\prod a_i)}\). For a fixed \(V_0\), the
sum of these weights over arrays in the specified row and
column ranges is at most
\[
       \ll X_0 W^{-k} V_0^{-(k-1)}
                    (1+\log(4L/V_0))^{k^2}.
 \tag{18}
\]
To prove this, use (15) with (14). Above \(V_0\) the integrand
vanishes, since a forest has rank its number of edges.
Below \(V_0\) the inequality (16) is strict by at least \(1/k\)
if the graph is not complete and \(v\le c_0 L\).
Let \(U_0=\min(V_0,\min_e T_e)\) for the complete support,
and \(U_0=W\) otherwise. Thus the estimate from the integral
has the extra factor \(O((U_0/V_0)^{1/k})\) in addition to
\(O((W/V_0)^{k-1})\). For fixed \(U_0\) at most
\[
       O_k\big((1+\log(4L/V_0))^{k^2}
                         (1+\log(V_0/U_0))^{k^2}\big)
\]
choices of the scales remain. The dyadic sum in \(U_0\) is
bounded after including the extra factor. This proves (18)
also for a support that is already a tree.

For actual tuples it suffices to treat
\[
          \sum_i \log(N_i/a_i)\le cL/2 .
 \tag{19}
\]
The excluded probability is \(O(e^{-c_1 L})\) for some
\(c_1>0\), by (9) and a union bound. On an equality the same
inequality holds on the column side. Group the two lists of
deficits by their integer parts. With row parts of total \(b\),
the column parts have total at most \(b+k\). There are
\(O_k((1+b)^{2k})\) choices, and \(X_0\) in (18) is at most
\(Xe^{-b}\). All product ranges are as in Section 3 for large
\(L\). Thus all such bins may be summed at constant cost.
The same rule applies to (17) multiplied over components.

We recover the primes above the cycle scale by a simultaneous
estimate on the **sampled** tuple. Fix a small \(\eta>0\)
such that \((k-\eta)\log k>k-1\). For every \(H\ge0\) there
is an event of probability at least \(1-O(e^{-c_2 H})\)
on which, for all dyadic cycle scales \(V_0\),
\[
        \nu_{>V_0}(m)\ \ge\ (k-\eta)\log(L/V_0)-H .
 \tag{20}
\]
Indeed for \(W\le V_0\le L\), (10), (9) and Mertens give
\[
        \mathbb E e^{-\theta\nu_{>V_0}(m)}
              \ll (V_0/L)^{k(1-e^{-\theta})}.
\]
Take small fixed \(\theta>0\), so
\(k(1-e^{-\theta})>(k-\eta)\theta\), apply Markov and sum a
geometric series. For \(V_0>L\) the claimed event is automatic.

Let \(C_1(\mathbf a)\) be the number of connected arrays with
row products \(\mathbf a\) and admissible column products.
On the intersection \(E\) of (19) and (20), (18) yields
\[
 \begin{split}
 \mathbb E\big[{\bf1}_E C_1(\mathbf a)e^{-Y_0(m)}\big]
  &\ll k^H\sum_{V_0}
       (1+\log(4L/V_0))^{k^2}
           (L/V_0)^{k-1-(k-\eta)\log k}\\
  &\ll k^H .
 \end{split} \tag{21}
\]
Indeed \(e^{-Y_0}=L^{k-1} k^{-\nu_{\le V_0}} k^{-\nu_{>V_0}}\);
use (20) for the last factor and divide by \(|\mathcal A|\).
This deals in particular with the scales at which a matching
in (16) would have caused a logarithmic loss.

## 5. All other collisions

For supports with \(2\le b<k\) components, order the components
arbitrarily and write their row and column counts as \(r_i,s_i\).
Write \(m_i\) for the product of the sampled factors in the
corresponding row set. For each fixed support, let \(C_b\)
count its arrays. By multiplying (17), summing the deficit bins
as above and dividing by \(|\mathcal A|\),
\[
 \mathbb E\left[{\bf1}_{(19)} C_b(\mathbf a)
             \prod_{i=1}^b s_i^{-\nu(m_i)}\right]
             \ll (1+\log L)^{k^3} L^{-(k-b)}.
 \tag{22}
\]
This estimate does not require equal numbers of rows and
columns within a component.

For any fixed \(\eta_1>0\) and \(H\ge0\), simultaneously
for all subsets \(J\subseteq\{1,\ldots,k\}\) one has
\[
    \left|\nu\left(\prod_{j\in J}a_j\right)-|J|B\right|
                      \le\eta_1\log L+H
 \tag{23}
\]
except on an event of probability \(O(e^{-c_3 H}L^{-c_3})\).
Indeed apply (11) with \(u=e^{\pm\theta}\) and small fixed
\(\theta>0\); the centered moment generating function is at
most \(O(\exp(O_k(\theta^2 B)))\), and \(B\le\log L\).

Put \(\beta=B/\log L\) and \(f_\beta(d)=
\beta d\log d-(d-1)\). If \(d=k-b+1\), then
\[
 \sum_i r_i\log s_i\le d\log d,\qquad
 f_\beta(d)\le \max(0,f_\beta(k))-\delta_k
                          \quad(2\le d<k).
 \tag{24}
\]
For the first bound let \(s_*=\max_i s_i\le d\).
The surplus \(k-b\) rows cost at most \((k-b)\log s_*\).
The remaining sum of the \(\log s_i\) is at most
\(\log s_*+(d-s_*)\log 2\), by \(s_i\le2^{s_i-1}\).
Use \(d\log(d/s_*)\ge d-s_*\).
For the second bound, strict convexity on \([1,k]\) for
\(\beta>0\) and \(f_\beta(1)=0\) give the strict inequality.
It also holds at \(\beta=0\). Compactness on \([0,1]\)
gives the stated gap whenever the range is nonempty.

Let \(C'\) be the sum over all these disconnected supports.
On (23),
\[
  \prod_i s_i^{\nu(m_i)} e^{-(Y_0)_+}
 \le \exp\left(B\sum_i r_i\log s_i
        -\max(0,f_\beta(k))\log L
        +O_k(\eta_1\log L+H)\right).
\]
Inserting this estimate in (22), using (24) and fixing
\(\eta_1\) sufficiently small, gives
\[
 \mathbb E\left[{\bf1}_{(19),(23)} C' e^{-(Y_0)_+}\right]
                  \ll L^{-\delta_k/2}\exp(O_k(H)).
 \tag{25}
\]
For \(k=2\), \(C'=0\). A support with \(k\) components and
no isolated vertices is a matching, giving a permutation.

To conclude, on (19) we have
\(M\le k!+C_1+C'\) and \(M_*\le C_1+C'\).
Use (21) and (25) with \(H\) a sufficiently small fixed
multiple of \(t\), then Markov's inequality and the exceptional
probabilities in (20), (23). For the upper tail of
\(\log M-(Y_0)_+\) these give \(O(e^{-\delta t})\);
bounded \(t\) are absorbed by the constant. For
\(M_*>0,\ Y_0\le-t\), (21) gives this bound for the connected
part. For the disconnected part use (25) directly with
\((Y_0)_+=0\); the event is empty for \(t>(k-1)\log L\).
Thus choose the small multiple in \(H\) also to make the
right side of (25) at most \(O(L^{-\delta_k/4})\) throughout
this latter range. The probability omitted in (19) is
acceptable throughout, since \(\log M\le kL\).
Together with (12) this proves (2) with \(Y_0\). Restore
\(Y\) by the bounded exponential moment of the fixed small
primes and \(Y\ge Y_0\).

Integrating gives (3). At \(z=1\),
\(\mathbb E\Omega(a_i)=\log L+O(1)\) by summing the counts
of multiples of prime powers and Mertens' estimate, also on
the stated subintervals. Because \(k\log k>k-1\), (23)
with sufficiently small \(\eta_1\) implies
\(\mathbb E(-Y)_+=O(1)\), proving (4).
All estimates used only upper bounds for collisions and a
lower bound for the input size. This proves the subinterval
version of Theorem 1 as well.

## 6. The Gaussian transition

For completeness, the requisite central limit theorem is
\[
            \frac{\Omega(m)-kB}{\sqrt{kB}}
                        \Longrightarrow G .
 \tag{26}
\]
For one coordinate count first distinct prime divisors with
\(z<p\le y=\exp(L/(\log L)^2)\). This range is nonempty
eventually under (1). For a product \(d\) of at most \(j\)
different such primes, with \(j\) fixed, (9) at the original
endpoint and that endpoint divided by \(d\) gives
\[
              \mathbb P(d\mid a_i)
                    =\frac{1+O_{j,A}(L^{-A})}{d}
\]
for every fixed \(A\). The same holds on the stated
subintervals: for an endpoint below \(\sqrt{N_i}\) bound
the contribution by \(O(\sqrt{N_i}/d)\) before normalization.
Thus for every fixed moment the count agrees with a sum of
independent Bernoulli variables of probabilities \(1/p\)
up to \(O_{j,A}(L^{-A}(1+\log L)^j)\), by expanding the
moment and grouping repeated primes. The independent sum
has mean \(B+O(1+\log\log L)\) and variance equal to this
mean up to \(O(1)\). Its standardized moments tend to the
normal moments, for example by expanding its cumulants:
each fixed cumulant is \(O_j(1+\log L)\).
The normal law is moment determinate, and
\(B\ge\epsilon\log L\).

The expected number of distinct prime divisors above \(y\) is
\(O(1+\log\log L)\): up to \(\sqrt{N_i}\) use (9) and
Mertens, and beyond that there is at most one.
Extra copies of primes cost \(O(1)\) in expectation. For
\(p^j\le\sqrt{N_i}\), \(j\ge2,\ p>z\), again use (9).
For larger powers use the ordinary estimate \(O(W/p^j)\);
\(\sum_{p^j>\sqrt{N_i},\ j\ge2}p^{-j}\ll N_i^{-1/16}\)
by bounding with \(N_i^{-1/16}\sum_{p,j\ge2}p^{-7j/8}\).
These errors are \(o(\sqrt B)\), proving (26) by independence
of the coordinates.

Now \(Y/\sigma=(\Omega(m)-kB)/\sqrt{kB}-h\); (2) implies
(5) and the ordinary normal limit. The central limit theorem
also gives
\(\mathbb P(|Y|\le B^{1/4})=o(1)\) uniformly in \(h\),
by continuity of the limiting distribution. On
\(Y<-B^{1/4}\), nonpermutation ties have negligible
probability by (2). On \(Y>B^{1/4}\), the reciprocal
\(1/M\) tends to zero in the sense that its contribution
to the expectation is \(o(1)\), again by (2); the probability
of only permutations there is \(o(1)\) as well. This proves
(6), and
\[
      D/|\mathcal A|=\mathbb E(1/M)
       =\mathbb E\left[\frac{{\bf1}_{Y<0}}{P(\mathbf a)}\right]+o(1),
 \tag{27}
\]
where \(P\) is the number of admissible permutations. Repeated
coordinates have negligible probability by (9), so we may
count permutations as maps of indices.

The function \(1/P\) is constant on boxes obtained by cutting
each coordinate at all interval endpoints of all the sides
(handling endpoint ties separately). The number of boxes is
bounded in terms of \(k\). Any boxes with a length below
\(\xi N_i\) in some coordinate have total probability
\(O_k(\xi)+o(1)\), with constants also depending on the
fixed minimum proportion, by (9). On all other boxes (26)
applies conditionally, so \(\mathbb P(Y<0)=\Phi(h)+o(1)\)
there. Let \(\xi\to0\). By (9) the remaining spatial average
of \(1/P\) is its average for uniform real points in the box
up to \(o(1)\). Its integral is precisely the volume of the
sorted image: each sorted vector with distinct coordinates
has \(P\) preimages, each with Jacobian one. For the original
box the sorted image is described by \(x_i\le N_i\) after
sorting both lists, by the ordering criterion for a feasible
matching. This volume is at least the box volume divided by
\(k!\). Using (9) in (27) proves (7). Finally (8) follows
from Mertens' product theorem and substitution.

## 7. Comparisons and scope

* N. Pippenger, [The average amount of information lost in
  multiplication](https://arxiv.org/abs/math/0408043), gives the
  order \(\log\log N\) for the two independent uniform factors.
  Formula (4) specifies the coefficient with bounded remainder,
  in natural-log units, and covers any fixed dimension.
* K. Ford, [The distribution of integers with a divisor in a given
  interval](https://doi.org/10.4007/annals.2008.168.367), and
  D. Koukoulopoulos, [Localized factorizations of integers](https://arxiv.org/abs/0809.1072),
  give the classical order estimates for distinct entries in two
  and higher dimensions. The sampling in (2) weights each entry
  by its multiplicity. K. Ford, M. R. Gabdullin and K. Pratt,
  [Integers with many divisors in a dyadic interval](https://arxiv.org/abs/2611.15534),
  study natural counts of integers with a prescribed lower
  threshold of divisors, a different sampling question.
* Ford, [Rough integers with a divisor in a given interval](https://arxiv.org/abs/1901.02548),
  Theorem 1 and Corollary 2, already locates the two-dimensional
  threshold \(1-1/\log 4\) and gives order bounds in a much
  larger range. Equation (8) concerns the profile, including the
  leading constant, at a moving cutoff. J. Schlitt,
  [Multiplication tables for integers with restricted prime factors](https://arxiv.org/abs/2603.19212),
  treats a fixed set of permitted primes with a relative density
  hypothesis, not this moving roughness restriction.
* Related information questions include B. Pouly,
  [Shifted-cofactor cancellation and a multiplicity threshold
  for product representations](https://hexagonmath.org/pdf/2611.01202v1)
  and [Observations and shift decoding in divisor incidences](https://hexagonmath.org/pdf/2611.01196v1).
  These treat harmonic divisor layers and recovery of additive
  displacements respectively; the latter also discusses the
  Gaussian transition supplied by Hall and Tenenbaum for local
  divisor maxima. A counting matrix for equal products and a
  normal law for the number of prime factors are classical tools.
* This is a paper argument. It grew out of the signed rough
  divisor windows in the B22 calculations. No conclusion about
  the full pointwise signed correlation, no formal verification
  and no blanket priority claim are intended.

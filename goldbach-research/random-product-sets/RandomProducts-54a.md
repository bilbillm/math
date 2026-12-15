# Random product sets: the Gaussian threshold for every subproduct

**Research note 54a.** 15 December 2026 UTC. AI-assisted paper
draft. This companion uses the deterministic multiplicity
estimates of Note 54. It concerns multiplicative combinatorics,
not a pointwise Goldbach estimate.

## 1. Model and results

Use a fixed number \(k\ge2\) of ordered slots. A color \(c\)
appears \(k_c\ge1\) times and \(\sum_c k_c=k\).
Write \(c(i)\) for the color of slot \(i\); all parameters
indexed by a slot are those of its color. Put
\[
 L=\max_i\log N_i,\quad W=\max(1,\log z),\quad B=\log(L/W),
 \qquad \mathcal U_i=\{1\le a\le N_i:P^-(a)>z\}.
\]
Here \(P^-\) denotes least prime factor, \(P^-(1)=\infty\).
As in Note 54 assume \(L\to\infty,\ \log N_i\ge c_0 L\),
\(z\ge1,\ W\le L^{1-\epsilon}\) for fixed \(c_0,\epsilon>0\).
Logarithms are natural.

For each color independently, form \(A_c\) by retaining each
integer in \(\mathcal U_c\) independently with probability
\(0<p_c\le1\). Repeated slots of the same color use the
**same** random set. Write \(p_i=p_{c(i)},\ A_i=A_{c(i)}\),
with slot subscripts understood throughout. Suppose
\[
             Q=\min_i p_i|\mathcal U_i|\longrightarrow\infty .
\]
The product set and its ordered multiplicity are
\[
 \mathcal D_A=\left\{\prod_i a_i:a_i\in A_i\right\},\qquad
 M_A(m)=\#\{\mathbf a\in\prod_i A_i:\prod_i a_i=m\}.
\]
For \(J\subseteq\{1,\ldots,k\}\), \(r=|J|\ge2\), put
\[
 \begin{split}
 m_J&=\prod_{i\in J}a_i,\qquad p_J=\prod_{i\in J}p_i,\\
 Y_J&=(\log r)\Omega(m_J)-(r-1)\log L,\\
 Z_J&=Y_J+\log p_J,\qquad
 F(\mathbf a)=\max(0,\max_J Z_J),
 \end{split} \tag{1}
\]
where \(\Omega\) counts prime factors with multiplicity, and
maxima and tests over \(J\) use only \(r\ge2\).

Here is an explicit Gaussian probability. With \(G_i\) independent
standard normal variables define
\[
 \begin{split}
 d_J&=\frac{(r-1)\log L-rB\log r-\log p_J}
                     {(\log r)\sqrt B},\\
 \Psi&=\mathbb P\left(\sum_{i\in J}G_i\le d_J
                               \text{ for every }J\right).
 \end{split} \tag{2}
\]
We also need a finite permutation factor \(\kappa\).
Take independent real \(x_i\) uniform on \((0,N_i]\).
For each \(i\) mark its own color as available. For each other
color \(c\), independently for each pair \((i,c)\), mark it
available with probability \(p_c\) if \(x_i\le N_c\), and
never otherwise. Let \(P\) be the number of permutations
\(\pi\) such that \(c(\pi(i))\) is available for \(i\) for
every \(i\). Define
\[
       \kappa=\mathbb E(1/P),\qquad
               1/k!\le\kappa\le1/\prod_c k_c!.
 \tag{3}
\]
If all probabilities tend to zero,
\(\kappa=1/\prod_c k_c!+o(1)\). With one color it is exactly
\(1/k!\).

**Theorem 1.** For every sequence of the above parameters,
\[
          \frac{|\mathcal D_A|}{\prod_i|A_i|}
                       =\kappa\Psi+o_{\mathbb P}(1).
 \tag{4}
\]
Empty denominators can be assigned zero. This is an additive
estimate on the scale of the number of tuples, even when
\(\Psi\to0\).

**Theorem 2.** Plant a uniformly sampled ordered tuple of
pairwise distinct values from \(\prod_i\mathcal U_i\), forcing
its entries to be retained in their assigned colors and taking
all other membership decisions independently as before. For
constants \(C,\delta>0\), uniformly in \(t\ge0\),
\[
 \mathbb P_{\rm pl}\left(
       |\log M_A(\prod_i a_i)-F(\mathbf a)|>t\right)
                     \le C e^{-\delta t}.
 \tag{5}
\]
The same holds if \(M_A\) counts only tuples with pairwise
distinct values. The constants may depend on the fixed
dimension, \(c_0,\epsilon\). In particular the conditional
entropy of the planted tuple given the sets and the product
is \(\mathbb E_{\rm pl} F+O(1)\).
The joint law in this theorem and the law obtained by first
sampling the sets as usual and then a uniform tuple in their
product have total variation distance \(o(1)\); we do not
transfer the exponential tail to the latter law without an
additive error.

## 2. Thresholds and an intersection example

For an ordinary table \(z=1\), (4) gives the exact criterion
\[
 \frac{|\mathcal D_A|}{\prod_c (|A_c|^{k_c}/k_c!)}
                      \longrightarrow 1\quad\text{in probability}
 \quad\Longleftrightarrow\quad
 \frac{(r\log r-r+1)\log L+\log p_J}{\sqrt{\log L}}
                     \longrightarrow-\infty
                    \quad\text{for every }J.
 \tag{6}
\]
Indeed the criterion on the right is equivalent to all
\(d_J\to+\infty\), necessary and sufficient for \(\Psi\to1\).
Moreover by its two-slot cases \(\max_{i\ne j}p_i p_j\to0\).
For a permutation changing a color to be available requires
at least two cross-color decisions, with different source slots
and different destination slots. Hence in this case
\(\kappa\prod_c k_c!\to1\). Necessity uses the upper bound
in (3).

With one color, including the moving rough cutoff, put
\[
        h_p=\frac{(k-1)\log L-kB\log k-k\log p}
                          {(\log k)\sqrt{kB}}.
\]
Then
\[
           \frac{|A^k|}{|A|^k/k!}=\Phi(h_p)+o_{\mathbb P}(1),
 \tag{7}
\]
where \(A^k\) is the set of all \(k\)-fold products and \(\Phi\)
is the standard normal cdf. To see why proper subsets can be
dropped here, take a subsequence on which \(\beta=B/\log L\)
and \((\log p)/\log L\) have limits, allowing \(-\infty\)
for the latter. For a finite latter limit the limiting mean
exponents as functions of \(r\) are the limits of
\[
         \beta r\log r-(r-1)+r(\log p)/\log L .
\]
This limiting function is strictly convex, with nonpositive
value at 1. If its value at \(k\) is positive, the full test
already gives a probability tending to zero. Otherwise all
proper tests are strictly subcritical. If the thinning term
tends to \(-\infty\) all tests are subcritical. This proves
(7) along all sequences.

Different colors can require more than one test. Take
\(z=1,\ N_i=N\), two slots of color \(A\) and one of color
\(B'\). Write \(b_r=r\log r-r+1\), and take
\(p_A=L^{-b_2/2},\ p_{B'}=L^{-(b_3-b_2)}\).
Only \(J=\{1,2\}\) and \(J=\{1,2,3\}\) are critical. Thus
\[
  \frac{|A^2 B'|}{|A|^2|B'|/2}
       \ \longrightarrow\
   \frac14+\frac{\arcsin\sqrt{2/3}}{2\pi}
 \quad\text{in probability}.
 \tag{8}
\]
Indeed the two Gaussian sums have correlation \(\sqrt{2/3}\);
the probability follows by measuring the angle of the two
half-planes in standard normal coordinates.

## 3. The planted law and the multiplicity bound

Write \(\mathcal U=\prod_i\mathcal U_i\) and superscript
\(\ne\) for the restriction to pairwise distinct values.
Then \(|\mathcal U^\ne|\sim|\mathcal U|\) by Note 54, (9).
Let \(T_A=\prod_i|A_i|\) and
\(T_A^\ne=|(\prod_i A_i)^\ne|\). Set
\(T_0=\prod_i(p_i|\mathcal U_i|)\).
By ordinary binomial moments \(T_A/T_0\to1\) in mean square:
for every fixed exponent the normalized moments of each set
size tend to one, by expansion in falling factorials and
\(Q\to\infty\). Also
\[
             \mathbb E T_A^\ne=|\mathcal U^\ne|\prod_i p_i
                         \sim T_0 .
 \tag{9}
\]
Consequently \((T_A-T_A^\ne)/T_0\to0\) in mean, and
\(T_A^\ne/T_0\to1\) in mean. In the planted law the density
of the sets relative to their usual law is precisely
\(T_A^\ne/\mathbb E T_A^\ne\); conditional on the sets the
tuple is uniform among the distinct-valued tuples. This proves
the total variation assertion, since the probability of a tie
in the ordinary two-stage law is \(o(1)\).

We prove the lower tail first. In (1) use
\(\nu(d)=\sum_{p>k^4}v_p(d)\) instead of \(\Omega\), writing
\(Z_J^0,F^0\) for the resulting quantities. The omitted part
of the log bound has a bounded exponential moment by Note 54,
Section 2, since the sampled tuple is uniform conditional on
an event of probability \(1-o(1)\).
For a fixed \(J\) use the planting experiment on just these
\(r\) slots. By (9) in this smaller dimension,
\[
 \mathbb E_{{\rm pl},J}\frac{\exp Z_J^0}
                             {M^\ne_{A,J}(m_J)}
 \ \le\
 \frac{1}{|\mathcal U_J^\ne|L^{r-1}}
 \sum_{\substack{d\le\prod_{i\in J}N_i\\P^-(d)>z}}
                           r^{\nu(d)}\ll1 .
 \tag{10}
\]
Indeed in the tilted set law, summing over planted subtuples
first cancels the denominator for each represented product,
and the factor \(p_J\) cancels the thinning in the expected
tuple count. The last step is Note 54, (11), with base \(r\).
The law of the subtuple under full planting has density at most
2 with respect to the smaller uniform distinct-valued sample
for large \(L\). The other forced memberships can only increase
\(M^\ne_{A,J}(m_J)\). Every such representation extends by
the remaining original slots to an ordered representation
of the full product, possibly with tied values. Thus (10)
gives the lower tail for \(\log M_A\) by Markov and the
union bound. To transfer it to \(M_A^\ne\), note that
\[
     \mathbb E_{\rm pl}\frac{M_A(m)}{M_A^\ne(m)}
                  \le\frac{\mathbb E T_A}{\mathbb E T_A^\ne}
                  \ll1,\qquad m=\prod_i a_i .
 \tag{11}
\]
This follows by the same cancellation, summing over represented
products for each realization of the sets.

For the upper tail fix the planted tuple, and consider any
other distinct-valued tuple with the same product. Match every
common value that occurs in the same color. The unmatched
input slots form \(J\), and the remaining output slots have
the same color counts as \(J\). If the representation is not
a permutation then \(r\ge2\), and the remainder is a
nonpermutation representation of \(m_J\). For each arrangement
of the matched positions, each such distinct-valued remainder
that really has no more matches has conditional probability
exactly \(p_J\): all remaining color-value membership decisions
are different and none has been forced. Thus the conditional
expected number of nonpermutation representations with distinct
values is bounded by
\[
           O_k(1)\sum_J p_J M_{*,J}(\mathbf a_J),
 \tag{12}
\]
using the deterministic tables. Note 54, (2), applies to
all such subtuples with constants changed by bounded factors.
Indeed one can rescale by their own largest log side; the
change in \(Y_J\) is \(O_k(1+|\log c_0|)\) and the roughness
hypothesis persists on decreasing \(\epsilon\) slightly.

Except on an event of probability \(O(e^{-\delta t})\),
every \(J\) with \(Y_J<-t/4\) has \(M_{*,J}=0\), and for
the others the deterministic ordered count is at most
\(\exp((Y_J)_++t/4)\). This follows from Note 54, (2), and
the bound on the marginal density of the subtuple. Then
(12) is \(O_k(\exp(F+t/2))\).
Adding at most \(k!\) permutations and using Markov gives
the upper tail for \(M_A^\ne\); (11) transfers it to \(M_A\).
This proves (5) and its entropy assertion.

In particular, for every \(t\ge1\), the same argument gives
\[
 \mathbb P_{\rm pl}\big(
   \text{a distinct-valued nonpermutation representation survives},
                      \ \max_J Z_J\le-t\big)\ll e^{-\delta t}.
 \tag{13}
\]
Indeed on the good event just used,
\(p_J\exp((Y_J)_++t/4)\le e^{-t/2}\)
whenever \(Y_J\ge-t/4\) and \(Z_J\le-t\).

## 4. Counting the surviving distinct products

Let \(P_A(\mathbf a)\) count admissible permutations of the
distinct-valued tuple. On the planted space, take \(t=B^{1/4}\).
The probability of \(|Z_J|\le t\) for any \(J\) is \(o(1)\)
by the independent coordinate version of Note 54, (26), since
each limiting one-dimensional law is continuous, also for
moving centers. By (5) and (13),
\[
 \mathbb E_{\rm pl}
 \left|\frac1{M_A^\ne(m)}-
       \frac{{\bf1}_{\max_J Z_J<0}}{P_A(\mathbf a)}\right|=o(1).
 \tag{14}
\]
Indeed above the transition the first reciprocal is typically
at most \(\exp(-t/2)\); below it there are only permutations
with high probability.

Write \(R_A\) for the sum of the second term inside (14) over
all distinct-valued tuples in the random table. Multiplying
(14) by \(\mathbb E T_A^\ne\), the sum of the first reciprocal
counts precisely the products with distinct-valued inputs.
The number of other products is bounded by \(T_A-T_A^\ne\).
Hence \(\mathbb E||\mathcal D_A|-R_A|=o(T_0)\).

We have \(\operatorname{Var}(R_A)=o(T_0^2)\). To see this,
expand \(R_A\) over deterministic tuples with distinct values,
setting the summand to zero if the tuple is absent. Each
summand is bounded by the indicator of presence and depends
only on the memberships of its own values. Disjoint value
sets therefore give zero covariance. For a fixed nonempty
pattern of common values between two tuples, each match of
slot \(i\) to slot \(j\) costs a factor at most
\(1/\max(|\mathcal U_i|,|\mathcal U_j|)\) in the number of
choices relative to \(|\mathcal U|^2\). The joint probability
of presence costs a factor \(1/p_i\) relative to
\((\prod_i p_i)^2\) when this match is in the same color,
and one otherwise. The combined factor is at most \(1/Q\)
per match. Summing the bounded number of patterns proves the
variance assertion.

It remains to evaluate \(\mathbb E R_A/T_0\). Under planting,
the conditional expectation of \(1/P_A\) given the tuple is
the finite permutation experiment of (3) at those integer
values. This function is constant in each box cut out by
all side endpoints. As in Note 54, Section 6, boxes with
any side shorter than a fixed proportion \(\xi\) of its
coordinate cap cost \(O_k(\xi)+o(1)\). On the others the
coordinate central limit theorems hold independently, up to
the negligible condition of distinctness. Therefore all the
tests \(Z_J<0\) pass with probability \(\Psi+o(1)\) on each
such box. This statement for moving thresholds follows, for
example, by taking subsequences on which every \(d_J\)
converges in the extended reals and using that finitely many
proper Gaussian hyperplanes have probability zero.
The mass of each box is its relative continuous volume up to
\(o(1)\) by Note 54, (9). Letting \(\xi\to0\) proves
\(\mathbb E R_A/T_0=\kappa\Psi+o(1)\). Together with (9),
(14) and concentration this proves (4).

## 5. Prior work and dependency

* J. Cilleruelo, D. S. Ramana and O. Ramaré gave a sufficient
  sparsity condition for the ordinary two-slot model. See
  C. Sanna, [A note on product sets of random sets](https://arxiv.org/abs/1909.05188),
  Theorems 1.1 and 1.2. The independent sets and repeated
  powers in the present model already occur in Sanna. His
  sufficient condition allows more disparate side lengths;
  here we require comparable logarithms.
* D. Mastrostefano, [On maximal product sets of random
  sets](https://arxiv.org/html/2005.04663v2), established the
  sharp ordinary two-slot maximality criterion. In particular
  the occurrence of \(\log4-1\), the weighting by multiplicity,
  and the use of \(\Omega\) to find the threshold are prior.
  His Sections 4.2 and 5 give the relevant heuristic and
  a weighted collision upper bound. We do not claim the
  ordinary two-slot threshold as new. The point of (2)–(5)
  is the joint law for differently thinned subproducts,
  including repeated colors, the permutation correction and
  the moving rough cutoff.
* Note 54, *The information in an integer product:
  multiplicity, entropy and a rough-table transition*.
  Frozen source SHA-256
  d2e9810dcdb0b95eed8288b398e29880cb876c8a60034bdee4a4eaaf21e3380e.
  This is a paper argument, not a formal verification.

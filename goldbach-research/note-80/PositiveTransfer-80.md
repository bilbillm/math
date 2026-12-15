# A positive semiprime comparison for the ordinary Goldbach error

**Research note 80.** 15 December 2026 UTC. AI-assisted paper draft.

At the mean-square exponent \(19/8\) we transfer the
ordinary Goldbach error to the discrepancy for sums
of two products of primes. Each product has a
distinguished prime in either of two arbitrarily narrow
fixed power bands, centered at the fourth and fifth
roots. All the counting weights are positive. In
the mixed problem with one prime and one product,
the error has the opposite sign at this precision.
We use the external primitive Dirichlet critical-line
theorem [D].

The improvement by a fixed power is for the
comparison errors, not for the individual problems.
Our argument combines the large-value methods of
Zhou, Zou, Yang, Miao and Yang [Z] with a simultaneous
cancellation in three Heath-Brown expansions. The two
coefficients needed for the cancellation are \(3/4\)
and \(4/5\).

## 1. Statement

Let \(N\) be a sufficiently large integer. Write
\((u,v)\) for gcd and \(e(x)=\exp(2\pi i x)\).
Fix any \(0<\kappa\le1/100\).
Use label families
\[
 {\cal A}_0=\{1\},\qquad
 {\cal A}_1=\bigcup_{r=4,5}
    \{a\ {\rm prime}: N^{1/r-\kappa}\le a\le N^{1/r+\kappa}\}.
\]
Give label one weight \(c_1=1\), and a prime
in band \(r\) weight \(c_a=(r-1)/r\).
For \(x\ge 2a\) let \(w_a(x)=\log x/\log(x/a)\);
below \(2a\) set it to zero.
For \(i,j\) in \(\{0,1\}\), define
\[
 \begin{split}
 G_{ij}(n)&=\sum_{a\in{\cal A}_i,\ b\in{\cal A}_j}c_a c_b
    \sum_{\substack{ap+b\ell=n\\p,\ell\ {\rm prime}}}
                  \log(ap)\log(b\ell),\\
 M_{ij}(n)&=\sum_{a\in{\cal A}_i,\ b\in{\cal A}_j} c_a c_b
    J_{a,b}(n)\int_0^n w_a(x)w_b(n-x)\,dx,\\
 D_{ij}(n)&=G_{ij}(n)-M_{ij}(n).
 \end{split}                                                       \tag{1}
\]
Count all ordered choices, allowing coincidences; in
particular \(a=b\) is not excluded.
Write \(c_q^{\rm Ram}(n)\) for the Ramanujan sum and
\[
 h_q(a)=\frac{\mu(q/(q,a))}{\varphi(q/(q,a))},\qquad
 J_{a,b}(n)=\frac1{ab}\sum_{q\ge1}c_q^{\rm Ram}(n)h_q(a)h_q(b).
                                                                    \tag{2}
\]
This is explicit. With \(g=(a,b)\), it is zero
unless \((a,n)=(b,n)=g\); otherwise it equals
\(g\,\mathfrak S(abn/g^3)/(ab)\), where
\(\mathfrak S(v)=\prod_{p\mid v}p/(p-1)
\prod_{p\nmid v}(1-1/(p-1)^2)\) over primes.
This follows from Note 69, (7), or directly by
multiplying the local terms: at a prime \(p\) let the
least valuation among \(a,b,n\) be \(u\) with
multiplicity \(j_0\). The factor before dividing
by \(ab\) is \(p^u[1+(-1)^{j_0}(p-1)^{1-j_0}]\).

Let
\[
 {\cal E}(n)=\sum_{m=1}^{n-1}\Lambda(m)\Lambda(n-m)-n\mathfrak S(n)
\]
be the ordinary error with von Mangoldt weights.
Here \(\Lambda\) includes prime powers.

**Theorem.** With [D], for some \(\delta=\delta(\kappa)>0\),
\[
 \sum_{N<n\le2N}
 \big( |{\cal E}-D_{11}|^2+|{\cal E}+D_{01}|^2 \big)(n)
                         \ll_\kappa N^{19/8-\delta}.               \tag{3}
\]
The same holds with \(D_{00}\) in place of \({\cal E}\).

Thus existence of a fixed power saving over \(19/8\)
for any of the three individual squared sums is
equivalent to such a saving for all of them, allowing
different savings. This holds on all targets as well
as on even targets. The dependence of the bands on
the common scale \(N\) matters. There is no separation
condition between the labels, and the bands extend
to both sides of the indicated powers. This is not
the particular discrepancy of Note 79, which is for
B22, or a pointwise comparison.

## 2. A fourth moment with cancellation

Put \(Q=\sqrt N\). On the circle of mass one write
\(\|x\|\) for distance to an integer and set
\[
 \lambda_Y(x)=\min_{j\ge1}(j+Y\|jx\|),\qquad
 {\mathfrak d}=\{x: \lambda_N(x)\ge N^{1/3}/10\}.
\]
Write \(\lesssim\) for a bound up to
\(O_\epsilon(Q^\epsilon)\) for every \(\epsilon>0\).
In limiting arguments it allows \(Q^{o(1)}\)
uniformly along the selected sequence.
All length exponents below are to base \(Q\).

First use prime powers in both positions. Put
\(b(m)=\Lambda(m)/\log m\) for \(m\ge2\) and
\(b(1)=0\). Define
\[
 \begin{split}
 S(x)&=\sum_{m\le2N}\Lambda(m)e(mx),\\
 T_r(x)&=\sum_{\substack{ak\le2N,\ a,k\ge2\\
                    N^{1/r-\kappa}\le a\le N^{1/r+\kappa}}}
             b(a)b(k)\log(ak)e(akx),\\
 T(x)&=\tfrac34 T_4(x)+\tfrac45 T_5(x).
 \end{split}
\]
The analytic assertion is
\[
 \int_{\mathfrak d}|S+T|^4\ll_\kappa Q^{19/4-\epsilon_0},
 \qquad
 \int_{\mathfrak d}(|S|^4+|T_4|^4+|T_5|^4)\lesssim Q^{19/4}        \tag{4}
\]
for some \(\epsilon_0=\epsilon_0(\kappa)>0\).
In particular the improved estimate is for a
polynomial whose coefficients are **nonnegative**.
Both the sign and the weights are relevant.

We detail the large-value inputs and the cancellation
accounting. Write [C] for Note 79r1 and [S] for
Note 64r1. We use the dyadic local estimate
[C], (7), from [S], for \(\Lambda(k)\) with
a divisor-bounded coefficient at \(a\), on intervals
for \(a,k,ak\). The label one alone is allowed. For
\(T_r\), use \(\log(ak)=\log a+\log k\) and partial
summation on \(k\) for \(1/\log k\). At dyads with
\(k\) shorter than \(a\), the total mass
\(\lesssim Q^{1.04}\) is negligible at our
observations. All other dyads have \(a\ll Q^{.52}\).
Both before and after adding waves we have
coefficient bounds \(\lesssim1\) by the divisor bound.

Suppose a sum in (4) has a large fourth moment,
of exponent at least \(19/4\) in a limit along
some sequence. We take the combined wave \(S+T\)
for the first assertion, or one single wave for
the second. Use dyadic values \(H\le|F|<2H\)
of that wave \(F\), a maximal \(1/N\)-separated
set \(\Theta\) at the selected level on
\(\mathfrak d\), and \(R=|\Theta|\).
Select also a dyadic range of denominators of
the Farey cells of order \(\lfloor Q\rfloor\)
containing the observations, as in [Z], Section 2.2.
One may first partition by cell denominator range
and by height and then take the maximal separated
set. There are only logarithmically many choices
in each partition after discarding heights below one.
The covering and the additive large sieve imply
\[
                RH^4/N\gtrsim Q^{19/4},\qquad RH^2\lesssim N^2 .
\]
In a contradiction to the second estimate the
first exponent exceeds \(19/4\) by a fixed amount.
Take subsequences for limiting exponents and write
\[
 H=Q^{3/2-v+o(1)},\qquad R=Q^{1+2v-u+o(1)} .
\]
Thus \(u\ge0,\ u+2v\le1/4\) and
\(H\gtrsim Q^{11/8}\). As in [C], (8)–(9),
\[
 \begin{split}
 \lambda_N(x)&\gtrsim Q^{1-2v}\qquad(x\in\Theta),\\
 \#\{x\in\Theta:\|jx\|\le W/N\}&\lesssim W Q^{-1+2v}
                   \qquad(1\le j\le W\lesssim N).
 \end{split}                                                       \tag{5}
\]
Indeed the main terms at the points and in
\(1/N\) neighborhoods are
\(\lesssim N/\lambda_N(x)\lesssim N^{2/3}\).
Use length \(N\) up to constants in the local
error bounds and the same estimates on the
derivative divided by \(N\), by partial summation.
A nonempty count requires \(W\gg N^{1/3}\),
larger than all label lengths, as is the
minimizing budget in the first line. These
arguments include sums of the dyads.
In particular \(0\le v\le1/8\), by Dirichlet
approximation. The selected cell denominators
have exponent \(r_0\in[1-u,1]\):
each denominator accounts for \(\lesssim Q^{2v}\)
points by (5) and the Farey widths.
On these cells \(\lambda_N(x)\) is at least
half the cell denominator as in [Z], (2.10)
and the preceding argument.

## 3. Exact cancellation before selection

Use \(J=40,\ \mu_0=\mu_{\le Q^{1/16}}\)
and write \(*\) for Dirichlet convolution.
Expand every \(\Lambda\), including those in
\(b\), by
\[
 \Lambda=\sum_{j=1}^J(-1)^{j-1}{J\choose j}
         \mu_0^{*j}*{\bf1}^{*(j-1)}*\log .                        \tag{6}
\]
Indeed the \(J\)-fold power of
\(\delta_1-\mu_0*{\bf1}\) vanishes through
\(2N\). Call the \(j\) variables from
\({\bf1}^{*(j-1)}*\log\) the **flat slots**,
including the logarithmic one.
Choose \(0<\eta<\min(\kappa/3,1/100)\) and put
\(B_r=[Q^{2/r-\eta},Q^{2/r+\eta}]\) for \(r=4,5\).

We first consider the combined wave. For an
expansion term in \(S\), call its central part
of type \(r\) the tuples with \(r\) flat slots
in \(B_r\) and the product \(d\) of every other
variable at most \(Q^\eta\). These two types
are disjoint. In \(T_r\) take the part with
one flat slot in \(B_r\) on the \(a\) side and
\(r-1\) on the \(k\) side, again with the
combined remaining product at most \(Q^\eta\).
The test on \(a\) then holds automatically.

Here is the exact coefficient calculation.
Consider one expansion of \(\Lambda(m)\) with
\(h\ge1\) designated large flat slots, summed over
all choices of those slots, and fix their ordered
values of product \(P\). Fix the remaining product
\(d\le Q^\eta\). One may symmetrize the logarithm
among all \(j\) flat slots, since the choice and
the cuts are symmetric; the same conclusion
holds inside sums against a symmetric function of
the designated values. All small Möbius slots
now have no effective cutoff. The small slots
without a logarithm give
\(\mu^{*j}*{\bf1}^{*(j-h)}=\mu^{*h}\).
A logarithm on one small flat slot replaces
this by \(\mu^{*h}*\Lambda\).
Thus the aggregate coefficient, in this
symmetric convention, is
\[
 \sum_{j=h}^J(-1)^{j-1}{J\choose j}{j\choose h}
    \frac{\mu^{*h}(d)\log P+(j-h)(\mu^{*h}*\Lambda)(d)}{j}
          =\frac{(-1)^{h-1}}h\mu^{*h}(d)\log(Pd).                 \tag{7}
\]
In using (7) we have \(h<J\). The sum of signed
binomials with \(1/j\) is \((-1)^{h-1}/h\),
by integrating the binomial expansion, and
without \(1/j\) it is zero. Also
\(\mu^{*h}*\Lambda=-(\log\cdot\mu^{*h})/h\)
by logarithmic differentiation of the convolution
inverse. For \(b(m)\) the last logarithm in
(7) cancels exactly.

Consequently at any fixed ordered \(r\)-tuple of
large slots and small product \(d\), in symmetric sums
with \(m=Pd\le2N\), the central coefficients for
\(S,T_r\) are respectively
\[
  \frac{(-1)^{r-1}}r\mu^{*r}(d)\log m,\qquad
  \frac{(-1)^{r-2}}{r-1}\mu^{*r}(d)\log m .                       \tag{8}
\]
For the latter, use the first ordered slot on
the \(a\) side and sum the two small products
over \(d_1d_2=d\). There is no extra factor
\(r\): both sides sum over all ordered \(r\)-tuples,
not unordered multisets. This proves central
cancellation in \(S+T\), even for repeated values.
Carry out this deletion only in the combined wave;
in a single wave keep the whole expansion.

## 4. What can retain a large pairing?

Pair with the fixed phases
\(\rho_x=\overline{F(x)}/|F(x)|\) on \(\Theta\).
The modulus of the pairing with \(F\) is
\(\gtrsim RH\). Select a term after the preceding
operations and split all variables into dyads.
Individual variables may be cut at the band
endpoints, and the remaining cuts on products
kept as interval tests or their complements.
There are boundedly many tests per tuple.
The divisors \(1/\log a,1/\log k\) with
\(a,k\ge2\) can be separated into product
prefix tests by partial summation with bounded
mass, and \(\log(ak)\) is a sum of individual logs.
Hence a box meeting the restrictions, with
the original band tests still in place and
coefficient factors of size \(\lesssim1\),
retains a pairing of modulus \(\gtrsim RH\).
If necessary one first fixes the prefix tests and
then selects a box meeting them. For excluding the
central parts one can use the disjoint alternatives
on the number of slots in each band and on the
remaining products. This does not require
subtraction of a previously deleted central tuple.

Let the length product have exponent \(2-c\).
By Cauchy and the large sieve, \(0\le c\le u\).
In a retained box a flat or logarithmic slot
cannot have exponent \(b>5/8\). Indeed, before
separating any interval tests, fix the product
of its companions. The geometric bound and
partial summation cost
\[
 \lesssim\sum_{s\lesssim Q^{2-b}}\min(Q^{b+o(1)},1/\|sx\|).
\]
This is \(o(H)\) uniformly, as in [C], Section 4.
For example take a uniform lower bound
\(\lambda_N(x)\ge Q^{1-2v-\epsilon(Q)}\) with
\(\epsilon(Q)\to0^+\). Dirichlet approximation
up to \(\lceil4Q^{1+2v+\epsilon(Q)}\rceil\)
gives reduced denominator
\(Q^{1-2v-o(1)}\le q\le Q^{1+2v+o(1)}\).
The block bound is
\(\lesssim Q^2/q+Q^{2-b}+q+Q^b\) for
\(b<11/8\); from \(11/8\) onwards all the
\(s\) are below \(q\) by a power and the
bound is \(\lesssim q\).

Separate integer product tests by the half-integer
Perron rule of [C], Section 3, with polynomial
truncations high enough for power-negligible
errors and logarithmic total mass. The twists are
fixed simultaneously on all observations. Some
choice retains the pairing. Then for every subset
of the atom exponents with sum \(p<1+c-2v\),
[Z], Lemma 3.2, in the form [C], (10), gives
\[
 {RH^4\over N}\lesssim Q^{5-(p+c)/2}
       +Q^{5-p-c+2v}+Q^{4+4v-2c}.                                \tag{9}
\]
This use needs only (5), the pairing, the product
length and divisor-bounded separated coefficients.
In particular the open interval
\[
                 (1/2-c,\ 1+c-2v)                               \tag{10}
\]
is forbidden for any such subset.
If there is a fixed excess over \(19/4\) the
left endpoint is forbidden too. These tests also
apply to any separated refinement retaining the
pairing on the same observations.

Merge groups while their combined exponent is
at most \(1/2-c\), starting with the individual
atoms, all at most this size by (10) and the
slot bounds. Any two final groups sum to at
least \(1+c-2v\ge3/4\). The groups sum to
\(2-c\), so there are four or five, by averaging.
We show that the only possible original lists
of positive atom exponents are
\[
 \underbrace{1/2,\ldots,1/2}_{4},\qquad
 \underbrace{2/5,\ldots,2/5}_{5}.                                 \tag{11}
\]
For both, \(c=0\), the atoms are flat slots and
there is no fixed excess. The distinction between
atoms and groups in (11) is essential for using
the exact cancellation.

## 5. Five groups

First suppose a group is at the left endpoint
\(1/2-c\). Applying (9) there excludes a fixed
excess. With four other groups, each would have
to be at least \(1/2+2c-2v\ge1/4\), which alone
does not suffice. We make the following convention
to handle this case. If any of the five groups
has exponent \(1/2-c\), the others sum to \(3/2\);
any two of the others sum to at least
\(1+c-2v\ge3/4\). Thus all four others equal
\(3/8,\ c=0,\ v=1/8\). No \(3/8\) group can
split into two positive parts: adding the smaller
part to \(1/2\) violates (10). This case will be
excluded in Section 6.

Suppose now that the five groups are strictly
below \(1/2-c\). We give the details of applying
[Z] on the closed boundary since their contradiction
is stated for a strict excess. Put
\[
        w=2v-1/5,\qquad U=1+c-2v .
\]
Averaging gives \(w\ge7c/5\ge0\), and
\(u+w\le1/20\). We claim that \(w=0\).
For the proof suppose \(w>0\).

In the smallest group, of exponent \(h\), one
has \((4U-2+c)/3\le h\le(2-c)/5\). A subset
of that group of size \(x\le1/4\) can be added
to any other group without reaching \(U\),
so \(x\le1/2-c-h_{\max}\le1/10\) using the
largest group. A subset with \(x>1/4\) must
satisfy \(x\ge(4U-2+c)/3\ge1/3\) by adding it
to each other group and summing. Consequently
there is exactly one atom of size \(>1/4\),
since accumulating atoms of size at most \(1/10\)
until first exceeding \(1/10\) is impossible.
It is a flat slot. Extract a prime in it by the
ordered prime prefix of [Z], Section 4.1, at
threshold \(Q^{1/7}\). Namely stop just after
the first prime making the prefix at least that
large. The preceding product has exponent at
most \(1/7\), the remaining factor at most
\(2/5-1/7\). Return to the box before separation,
retain a refined box and separate as in [Z],
including the ordering by prime size and the
stopping test. Both bounds on the other pieces
are strictly below \(1/3\). Applying the same
subset test, the crossing prime therefore has
exponent
\[
 a=2/5+d,\qquad (5c-4w)/3\le d\le-c/5 .
\]
Now we have exactly [Z], (4.2), in the following
notation: the number of observations there is
\(R\), their height is \(H\), the full length
is \(N\) up to constants, product length has
exponent \(2-c\), and the complementary bandwidth
has exponent \(b=2-a\). All the estimates in
[Z], Sections 4.2 through 6.6, concern this
pairing, the separated complementary coefficients
of size \(\lesssim1\), and the observations
specified above, not the von Mangoldt coefficients
of the original wave. In particular (5) supplies
[Z], (2.11), including all its subpower
enlargements.

For precision we check the margins in this use.
We quote the graph and path counts in [Z] with
their auxiliary parameters, replacing their
denominator exponent \(r\) by \(r_0\) and
their graph loss \(H\) by \(H_G\).
The deletions in Section 4.2 use
\(2a<r_0,\ 2(r_0-a)<b<2r_0\) and
\(\Delta=a-2v-2u\ge1/12>0\).
Selection in (4.5), (5.1)–(5.6) gives
\[
 \begin{split}
 &0\le\pi_0\le\sigma\le u,\qquad
 0\le e_0\le u-\pi_0,\quad \xi\ge0,\\
 &\lambda=(2d+w-2\sigma)_+\le w,\qquad
 H_G=2(u-e_0)+2\sigma-3\pi_0-\xi+\lambda,\\
 &z_*=6/5+w+2u+4\sigma-3e_0-4\pi_0-\xi+2\lambda .
 \end{split}                                                      \tag{12}
\]
The repeated-label deletions have strict margin:
\(a-2u-\lambda>\sigma\) and
\(H_G+\sigma\le5u+w\le1/4<a\).
In particular the graph has minimum degree
\(\gtrsim Q^{2a-H_G}\).
The lift of Section 5.3 uses only distinct
primes and (5), with budgets below the
complementary length by a power.
For the two-step paths in Section 6,
\[
 H_G\le1/5-3w,\qquad
 z_*\le3/2-3w,\qquad z_*<4a\le b.
\]
Indeed with \(\lambda=0\),
\(z_*-4a\le-2/5+6u+19w/3<0\);
otherwise \(z_*-4a\le-2/5+2u+3w<0\).
Thus the plane step (6.5) is strict.
In (6.6) the denominator count still costs
at most \(Q^{3/5+o(1)}\).
With \(g=4/5-w\), the exponents for
discarding common factors and small budgets
in Section 6.3 are bounded respectively by
\(2H_G+3/5-g-a\) and \(2H_G-d-g\),
both negative. The primitive path exclusions
in Lemma 6.1 use
\(z_*-6/5-a\le-1/30\).
This includes \(a=1/3\); there is no loss of a
strict margin there.

Consequently the upper-to-lower path comparison
in [Z], Section 6.6, is applicable. Its two
exponents are bounded above by
\[
 H_G-g/2+3/20\le-1/20-5w/2,\qquad
 -4/5+16u+61w/6 \le -35w/6 .
\]
Both are strictly negative. This contradiction
proves the claim. We used the inequality before
the last weakening to \(16(u+w-1/20)\) in [Z].

For \(w=0\), necessarily \(c=0\) and all five
groups equal \(2/5\). If there were a fixed
excess then \(u<1/20\) and the same argument
would apply with its second exponent strictly
negative. No group can split into two positive
parts: the subset test in the smallest group
applies to every group and forces an atom of
size at least \((4U-2)/3=2/5\).
This gives the second list of (11).

## 6. Four groups and the split endpoint

With four groups their sum \(2-c\) forces
\(c=0\) and all groups equal to \(1/2\). By
(9) there is no fixed excess. If any group
splits into two positive parts, each part is at
least \(1/2-2v\ge1/4\), by adding to another
group. Hence a split means exactly two atoms
of exponent \(1/4\), with \(v=1/8\).
Otherwise we have the first list in (11).

We must exclude the split and the exceptional
case from the beginning of Section 5. They have
\[
                v=1/8,\quad u=c=0,\quad
            R=Q^{5/4+o(1)},\qquad H=Q^{11/8+o(1)}.                \tag{13}
\]
In the exceptional case extract one prime from
an atom of size \(3/8\). In the split case
extract a prime from each of the two atoms of
size \(1/4\). Both are flat slots. Use the
ordered prefix at \(Q^{1/8}\) as in [C],
Section 4, retaining the dyad of each old atom,
all ordering tests and the crossing rule.
For each such atom the only positive piece in
the retained refinement must be the crossing
prime. Indeed any positive piece smaller than
\(1/4\) would violate (10) by adding it to
a disjoint group of exponent \(1/2\). The
preceding products have size exponent at most
\(1/8\), and the residuals at most \(1/4\) or
\(1/8\), respectively. In the \(3/8\) case
a residual of exponent \(1/4\) would itself
force a forbidden smaller piece. These tests
use Perron separation just to determine the
possible exponents of a retained box.

We specify how to keep the complementary factors
untwisted in the split case. Before separation
the selected refined dyadic box has the large
pairing (one can always select such a box first).
All the new nonprime pieces of the two split
atoms have subpower length and can be fixed
individually. The positive-exponent atoms not
refined are flat slots of exponents at most
\(1/2\); all zero-exponent factors can also be
fixed. The remaining order and stopping tests
of each refinement now restrict a single prime.
To make each remaining product cut rectangular,
partition each remaining coordinate dyad of
length \(V\) into \(O(D)\) intervals of length
\(O(V/D)\), with \(D=Q^{o(1)}\) tending to
infinity. Ignore boxes straddling a boundary.
There are \(\lesssim N/D\) tuples lost:
for each nonconstant test fix all but one
positive-exponent coordinate in the product.
Its possible values near the boundary lie in
an interval of length \(O(V/D)\). The sum of
coefficient squares for these errors is
\(\lesssim N/D\) by divisor multiplicity, with
the subpower losses independent of \(D\).
Thus their pairing costs \(\lesssim RH/\sqrt D\)
by the large sieve and (13). Choose \(D\)
subpower large enough to make this negligible.
A single rectangle and the fixed small factors
can now be retained with subpower loss.
Logarithms of products may be split into sums.
The same procedure works in the \(3/8\) case.

We are left with one of the following two
situations, with \(p,p'\) prime and coefficients
of size \(\lesssim1\):
\[
 \begin{split}
 &RH\lesssim\sum_{x\in\Theta}\sum_{p\sim M}|C(px)|,
      \qquad M=Q^{a+o(1)},\\
 &a=3/8:\quad C(y)=\sum_{m\lesssim N/M} b_m e(my),\\
 &a=1/4:\quad C(y)=\sum_{p'\sim M'} b_{p'}C_2(p'y),
                    \qquad M'=Q^{1/4+o(1)} .
 \end{split}                                                      \tag{14}
\]
In the last line \(C_2\) is a product sum of
length exponent \(3/2\), meaning a sum of
\(e(d m_1\cdots m_j z)\) with independent
variables on intervals in dyads, a fixed
subpower integer \(d\), and ordinary or
logarithmic weights on each variable.
The prime weight \(b_{p'}\) in \(C\) is ordinary
or logarithmic on an interval, up to a harmless
constant. Neither polynomial has Mellin twists.

Now apply [C], Sections 5–7. We explain exactly
the required inputs. By (5) and (13), cells with
\(\lambda_N(x)\le Q^{1-\epsilon}\) account for
\(\lesssim R Q^{-2\epsilon}\) points, for each
fixed small \(\epsilon>0\), by summing over
denominators. Their removal from the retained
pairing is negligible by Cauchy and the large
sieve. Let the slack decrease sufficiently
slowly so that \(\lambda_N(x)=Q^{1+o(1)}\)
on the remaining observations. This is the
grid hypothesis [C], (12). It allows the
enlarged Dirichlet cut in that paper. Thus
[C], (15)–(23), and the repeated-image argument
following (23) exclude \(a=3/8\) verbatim.

For \(a=1/4\) we verify the local input for
\(C,C_2\) in Section 7 below. On the first
selected level \(Q^{9/8+\sigma+o(1)}\),
the height of \(px\) at length \(Q^{7/4+o(1)}\)
is at least \(Q^{3/4-o(1)}\) by projection.
The main part in Section 7 is \(\lesssim Q\)
there. Hence [C], (25), and the graph exclusion
of \(\sigma=0\) give \(0<\sigma\le3/16\).
The samples have the count in [C], (14), with
\(b=7/4,\ \nu'=5/4-2\sigma\). Removing a smaller
order subset gives heights at least
\(Q^{7/8-o(1)}\) as in [C], Section 6.
After the second prime dilation the height
is at least \(Q^{5/8-o(1)}\) and the main part
at most \(Q^{7/8+o(1)}\).
Thus the second level \(Q^{7/8+\sigma+\tau+o(1)}\)
has \(0<\tau\le1/4-\sigma\), using the last
graph test and the pointwise bound as in [C],
(27). No special property of the long coefficients
is used in the subsequent collision. Indeed [C],
(24), (26), (28) prune repeated images from both
prime lists on the original observations. The
joint triples give a squared fiber count
\(\gtrsim Q^{7/4}\) in [C], (29); shared prime
labels cost \(o(Q^{7/4})\) by the two strict
positivities and coprime collisions cost
\(\lesssim Q^{3/2}\) by the determinant bound
there. This eliminates the split.

It follows that (11) holds. In the ordinary
expansion either list would have been central.
In the expansion for \(T_r\) the exponent sum
on the label side is within \(2\kappa\) of
\(2/r\), so precisely one positive slot is
there, of exponent \(2/r\) in its matching
list. Again the tuple would have been central:
all other small factors have total exponent
zero. The fixed gaps between the inner and
outer bands make this conclusion valid at
finite large \(Q\) on a retained box meeting
the original restrictions. Thus for the
combined wave even limiting equality is
impossible. For single waves a strict excess
was already excluded. This proves (4) subject
to the promised local input.

## 7. The local input for the shorter products

Write \(Y\) for the nominal length of either
product in the last line of (14), including
the fixed subpower multiplier. Each coordinate
dyad has length parameter \(V_i\lesssim\sqrt Y\).
There is at most one prime coordinate.
For the polynomial \(C_*(h/s+\beta)\),
\(s\) polynomially bounded, \(|\beta|\le1\),
we have a splitting into \(M+E\) satisfying
\[
 \begin{split}
 |M|&\lesssim Y/(qT)+\sqrt Y,\qquad
       q=s/(h,s),\quad T=1+Y|\beta|,\\
 \sum_{h\bmod s}|E|^2&\lesssim sYT,\qquad
 \sum_{h\bmod s}\int_{-R_0}^{R_0}|E|^2d\beta
                \lesssim s(1+YR_0)\quad(0<R_0\le1).
 \end{split}                                                      \tag{15}
\]
Here \(C_*\) denotes \(C\) or \(C_2\), and the
same estimates hold for the derivative divided
by \(Y\). These estimates give the local count
and pointwise bound of [C], (8), at the levels
used in Section 6: \(Y/\lambda_Y\) dominates
\(Y/(qT)\), and both that term and \(\sqrt Y\)
are smaller than the level by a power on the
relevant neighborhoods. One uses the same
local Sobolev argument as in [C].

Here are details of (15). Split each coordinate
by \(g_i=(m_i,s)\), with a subpower number of
choices. Write \(m_i=g_i n_i\); the remaining
coprimality test is \((n_i,s/g_i)=1\).
For a prime coordinate with \(g_i>1\) the
prime itself is fixed and \(n_i=1\). Put
\[
       G=d\prod g_i,\quad s'=s/(s,G),\qquad
       V_i'=V_i/g_i,\qquad Y'=\prod V_i'=Y/G .
\]
The length parameters may be taken with
\(Y=d\prod V_i\); changes by bounded factors
are harmless. For each nonempty piece the
\(V_i'\) are bounded below by a constant.
The variable product \(u=\prod n_i\) consists
of units modulo \(s'\). Expand \(e(hGu/s)\)
in the characters \(\chi\bmod s'\).
The vectors of coefficients over \(h\bmod s\)
are orthogonal, of squared norm \(s/\varphi(s')\),
by additive orthogonality on the unit residues.
The principal coefficient has size
\(\lesssim 1/q'\) by the Ramanujan formula,
where \(q'=q/(q,G)\).

For each character the polynomials
\[
 A_i(t)=\sum_{n_i} a_i(n_i)\chi(n_i)(n_i/V_i')^{it}
\]
on the indicated intervals, including their
coprimality tests and weights, have splittings
\(A_i=E_i+{\bf1}_{\chi=\chi_0}P_i\) with
\[
       |E_i|\lesssim\sqrt{V_i'},\qquad
       |P_i|\lesssim V_i'/(1+|t|)                                  \tag{16}
\]
for all polynomially bounded twists. For a
fixed coordinate one may take \(P_i=0\).
For the prime coordinate these are [S], (8),
with removal of proper powers and primes
dividing the extra modulus, and partial
summation to remove the logarithm if needed.
For a flat coordinate they are the ordinary
Perron bounds from [D]. For clarity, inclusion
of the coprimality condition lifts the character
to modulus \(s/g_i\), a multiple of \(s'\);
a nonprincipal character stays nonprincipal.
In \(\Re z\ge1/2+\epsilon\) up to polynomial
heights the \(L\)-function is \(\lesssim1\)
after removing a principal pole in the
normalized form \((z-1)L(z,\chi)/(z+1)\).
This follows by applying Borel–Carathéodory
to the logarithm on a disk centered at \(2+i t_0\)
of radius just below \(3/2\), followed by
three circles from radius \(1/2\) to a radius
strictly between \(3/2-\epsilon\) and \(3/2\):
the logarithm is bounded at the inner circle
by the Euler product and \(O_\epsilon(\log Q)\)
on the outer one by the elementary polynomial
bound and zero exclusion. Interpolate on the
strictly intermediate circle through the point
of interest. With half-integer cutoffs and
truncation sufficiently higher than \(|t|\),
shifting Perron to \(1/2+\epsilon\) costs
\(\lesssim (V_i')^{1/2+\epsilon}\) on the
vertical segment, the horizontal pieces being
negligible. The residue is the integral of
the twist on the interval with outer half-unit
endpoints, times the principal density.
Take \(\epsilon\) arbitrarily small and use
partial summation for a logarithm. This proves
(16).

Insert a fixed smooth compactly supported
function of \(u/Y'\) equal to one on its
possible range inside \((0,\infty)\). The
Mellin inversion kernel for this cutoff times
\(e(\beta Y u/Y')\) is
\[
    K(z,t)=\frac1{2\pi}\int_0^\infty
                   \psi(v)e(zv)v^{-it}\,\frac{dv}{v},
                   \qquad z=Y\beta .
\]
It is \(O(T^{-1/2})\) on \(|t|\asymp T\)
by the second derivative estimate in \(\log v\)
and rapidly decreasing in \(T+|t|\) off a
sufficiently wide such range when \(T\) is
large, by integration by parts. For bounded
\(T\) use the bounded central range. Thus its
absolute mass is \(O(\sqrt T)\).
The map \(f(t)\mapsto\int K(z,t)f(t)\,dt\) is
bounded from \(L^2(dt)\) to \(L^2(dz)\)
by Mellin and ordinary Plancherel and the
fixed support. For the normalized derivative
only the cutoff changes.

Take for \(E\) the all-error product in (16)
after integration and character expansion.
The pointwise bound per character is
\(\lesssim\sqrt{Y'T}\). The integral of its
square on \(|\beta|\le R_0\) is
\(\lesssim (Y'/Y)(1+Y R_0)\), by Plancherel
with \(|t|\le C(1+Y R_0)\) and the rapid tail.
One can truncate all Mellin integrals at a
sufficiently large polynomial height, using
the trivial bounds for the original sums
beyond it. Orthogonality now gives (15) for
this error.

The remaining terms occur only at the principal
character. With two or more pole factors they
are \(\lesssim Y'/(q'T)\le Y/(qT)\) up to
subpower factors. With exactly one pole factor
they are
\[
   \lesssim\frac{\sqrt{Y'\max_i V_i'}}{q'\sqrt T}
      \lesssim \sqrt{Y\max_i V_i/(qT)} .
\]
Here \(G q'\ge q\). If \(qT\le\sqrt Y\) this
is \(\lesssim Y/(qT)\), and otherwise
\(\lesssim\sqrt Y\). Summing the pieces
proves the claimed input.

## 8. Genuine primes on the minor arcs

For \(i=0,1\) put
\[
       F_i(x)=\sum_{a\in{\cal A}_i} c_a
                  \sum_{p\le2N/a\ {\rm prime}}\log(ap)e(apx).
\]
The estimate (4) holds with \(S,T\) replaced
by \(F_0,F_1\) for the combined wave, and
the separate bounds hold for \(F_i\).
We justify the removal of proper powers.

The long-coordinate powers in a band \(a\sim A\)
cost \(\lesssim\sqrt{NA}\) in absolute size
and squared coefficient norm, negligible in
the fourth moment since \(A\ll Q^{.52}\).
This includes \(A=1\). For short-coordinate
powers keep \(\Lambda(k)\) on the long variable
and work first on a dyad \(A=Q^{a_0+o(1)}\),
\(.38\le a_0\le.52\). If the fourth moment
on \(\mathfrak d\) had limiting exponent at
least \(19/4\), the observations of Section 2
would satisfy (5). Now
\(RH^2\lesssim N^2/\sqrt A\) by the support
bound for the coefficients. It follows that
\[
          H\gtrsim Q^{11/8+a_0/4}\ge Q^{1.47},
       \qquad \lambda_N(x)\gtrsim Q^{.94}.
\]
For fixed short power \(a\) use the ordinary
prime-sum estimate at \(ax\), with length
\(Y\asymp N/A\):
\[
       \left|\sum_{2\le k\le2N/a}\Lambda(k)
                   \frac{\log(ak)}{\log k}e(kax)\right|
           \lesssim Y/\lambda_Y(ax)+Y^{3/4}.
\]
This is [C], (7), at a minimizing denominator,
by Dirichlet approximation, dyads and partial
summation, using \(Y\) up to constants for all
prefixes. Since
\(\lambda_N(x)\ll A\lambda_Y(ax)\), summing
over the \(\lesssim\sqrt A\) short powers costs
\[
           \lesssim Q^{1.06+a_0/2}+Q^{3/2-a_0/4},
\]
a contradiction. This proves a fixed power
saving on all proper-power removals; summing
dyads costs only logarithms.

Let \(Z=N^{1/3}\) and take the disjoint major
arcs at reduced \(h/q\), \(q\le Z\), of radii
\(Z/(qN)\). The complementary arcs \(\mathfrak m\)
are inside \(\mathfrak d\). By (4) and Cauchy,
for some \(\epsilon_1>0\),
\[
 \int_{\mathfrak m}\big(
                |F_0^2-F_1^2|^2+|F_0^2+F_0F_1|^2\big)
                \ll_\kappa N^{19/8-\epsilon_1} .                 \tag{17}
\]
Indeed factor out \(F_0+F_1\) in both terms.

## 9. Recovering the prediction

On the arc \(h/q+\beta\) write \(F_i=M_i^*+E_i^*\)
where
\[
   M_i^*(q,\beta)=\sum_{a\in{\cal A}_i}
    c_a\frac{h_q(a)}a
      \int_{2a}^{2N}w_a(x)e(x\beta)\,dx .
\]
We use
\[
 \begin{split}
 |M_i^*(q,\beta)|&\lesssim N/[q(1+N|\beta|)],\\
 \sum_{h\bmod q}^{*}|E_i^*(h,q,\beta)|^2
          &\lesssim N(A_*+q(1+N|\beta|)),\qquad A_*=Q^{.52}.
 \end{split}                                                       \tag{18}
\]
The star on \(h\) means reduced residues. The first
line holds also on the real line, by partial
summation and
\(\sum_{a\in{\cal A}_i}|h_q(a)|/a\ll
     q^{-1}\tau(q)^{O(1)}\log(2N)\).
For the latter, use \(|h_q(a)|\le
\tau(q)(q,a)/q\) and sum the common divisors.

For the second line one can use [S], Section 2,
with the prime weights. We give details to
specify the centering and endpoints. Split \(a,p\)
into dyads \(A,P\) with \(AP\le2N\).
Keep also the pieces with \(P<A\) in the
character calculation below. Primes dividing
the modulus cost \(\lesssim A_*\) per numerator
over all pieces, admissible on squaring since
\(A_*^2\le N\).

Group by \(g=(a,q)\), put \(s=q/g\), and on
units modulo \(s\) expand the additive phase
against characters of \(s\) as in Section 7.
The principal coefficient at a reduced numerator
is \(h_q(a)\). Separate the constraint \(ap\le2N\)
by Perron, and the logarithm into its two terms.
For the continuous term use the same product
cut with the half-unit displacement, i.e. the
bound \(2N+1/2\), restoring \(2N\) at the end
with cost \(\lesssim1\) on summing labels.
On a \(P\) interval beginning at or above 2,
the character sum on primes, with any polynomial
Mellin twist on the normalized variable, differs
from its principal integral against \(dt/\log t\)
by \(\lesssim\sqrt P\), by [S], (8), removing
powers and applying partial summation.
The analogous integral with the logarithmic
weight is against \(dt\). Moving the continuous
endpoints by bounded amounts is harmless here.
One can take half-open dyads starting at 2 for
both the discrete and continuous variables.

Use also the smooth Mellin kernel of Section 7
for \(e(ap\beta)\) on the product dyad,
of absolute mass \(O(\sqrt{T_0})\) with
\(T_0=1+AP|\beta|\). For the short polynomial
over \(a/g\) of length \(A/g\) the hybrid
character mean square on \(|t|\ll T_0\), with
any common twist shift, is
\(\lesssim (A/g+sT_0)A/g\), as in [S], Section 2.
This bound follows directly by integrating with
a smooth majorant and summing the characters:
the equal residue pairs have log distance
\(O(1/T_0)\) up to rapidly decaying tails, so
each index costs \(\lesssim1+(A/g)/(sT_0)\)
partners. The kernel has squared integral
\(O(1)\) with rapid tails. Cauchy in its variable,
the prime error bound, and orthogonality of
the additive coefficient vectors over all
numerators thus give squared sum
\[
       \lesssim \frac q{\varphi(s)}
                 P(A/g+sT_0)A/g
          \lesssim AP(A+qT_0).
\]
Here \(q/\varphi(s)\lesssim g\).
For the principal integral one reverses both
separations to obtain the asserted reference,
since \(t\mapsto at\) changes density by
\(1/a\). To detail the Perron truncation, at
height \(N^{20}\) the half-unit margin makes
the integer errors negligible; in the integral
the kernel error is bounded up to logarithms
by \(\min(1,N^{-20}/|\log(at/(2N+1/2))|)\).
On a dyad this costs \(\lesssim P N^{-20}\)
per label by direct integration. Truncate the
smooth Mellin kernel at the same height with
negligible error. These bounds establish (18).

By (18) the integrated squared errors of replacing
\(F_i F_j\) by \(M_i^*M_j^*\) over the major arcs
are \(\lesssim N^2(A_*+1)+NZ^3\).
Indeed the mixed terms cost
\[
   \lesssim N^2\sum_{q\le Z} q^{-2}
       \int_1^{1+Z/q}(A_*+qt)t^{-2}\,dt
       \lesssim N^2(A_*+1).
\]
For two errors use the squared second line of
(18), with \(A_*\ll Z\), and the arc lengths.
Both costs save a fixed power over \(N^{19/8}\).

After summing the reduced numerators with
\(e(-nh/q)\), extend the integral of the two
main terms times \(e(-n\beta)\) to the whole
line, and complete the sum over \(q\).
The first cost per target is
\(\lesssim (N/Z)\sum_{q\le Z}(q,n)/q\lesssim N/Z\)
and the second
\(\lesssim N\sum_{q>Z}(q,n)\tau(q)^{O(1)}/q^2
\lesssim N/Z\).
Use \(|c_q^{\rm Ram}(n)|\le(q,n)\),
the first line of (18) with its displayed
divisor loss, and sum over divisors of \(n\).
By ordinary Fourier inversion the completed
coefficient is exactly \(M_{ij}(n)\).
The squared sum of these last costs is
\(\lesssim N^{7/3}\).

Bessel on the circle, (17), and the major-arc
bounds prove (3) with \(D_{00}\). Finally the
ordinary proper-power terms cost
\(\lesssim\sqrt N\) at each target, and
\(M_{00}(n)=(n-4)\mathfrak S(n)\) for \(n\ge4\).
This proves the version for \({\cal E}\).

## 10. Inputs and distinctions

* [D] The external primitive Dirichlet critical-line
  theorem including conductor one, OpenAI family
  384 at commit
  0a7d702ba75db81ba09de7600adeefcd637588c1.
  This note does not rebuild that theorem.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang,
  *A mean-square estimate for the binary Goldbach
  problem under Dirichlet GRH*, Hexagon
  2612.01454v1, Theorem 1.1 and Sections 2–6.
  They prove \(\sum|{\cal E}(n)|^2\lesssim
  N^{19/8}\) in precisely this normalization.
  The bilinear test, prime extraction, graph
  lift and path inequalities are theirs.
  Their Section 1.1 explicitly identifies the
  endpoint in the path count. We use the
  inequalities up to that endpoint, not a claim
  that their proof excludes it.
* [C] Note 79r1, *A prime corner for the full B22
  mean square*, SHA-256
  234461a56e7ced1b3f96fc99f374d3bcbd1b7285401b39a6c0e2aa91e36d2d7b.
  We use in particular the two consecutive
  prime dilations with joint collision.
  [S] Note 64r1, *A scale-weighted mean square for
  the signed B22 integrals*, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  Section 2.
* The convolution identity (6) is due to D. R.
  Heath-Brown, *Prime numbers in short intervals
  and a generalized Vaughan identity*, Canadian
  Journal of Mathematics 34 (1982).
  Signed comparisons and truncated convolution
  logarithms already occur in Alpha Squared Labs,
  *Lean-Goldbach*, revision
  a6bda044bbd8c179aca1031c19e93a379beed934;
  see their README and CubeRootMarkedComparison.
  Their exceptional-set result and the comparison
  discussed in [Z], Section 1.2, concern a
  different reference and correction. For other
  uses of cofactor projections or semiprime
  correlations see Y. Li, Hexagon 2612.02050v1,
  and N. Evans, *Correlations of almost primes*,
  Mathematical Proceedings of the Cambridge
  Philosophical Society.

Our conclusion concerns the specific positive
semiprime counts (1), including the reversed sign
for their mixed comparison
after subtraction of the main terms. It is not
an improved bound for the exceptional set, a
new exponent for the ordinary error itself,
or a proof of Goldbach's conjecture.

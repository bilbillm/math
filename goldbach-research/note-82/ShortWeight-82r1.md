# Where an arbitrary short weight can affect the binary Goldbach mean square

**Research note 82, revision 1.** 16 December 2026 UTC. AI-assisted paper draft.

Put a bounded complex coefficient on each integer
label \(a\le N^{1/3}\), and count the products
\(ak\) with von Mangoldt weight on \(k\).
For sums or differences of two such products we
obtain the whole-interval squared error exponent
\(19/8\), up to arbitrarily small losses. We use
the external primitive Dirichlet critical-line
theorem [D]. The exponent for label one alone
is due to Zhou and collaborators [Z].

Only three label ranges can be relevant at this
precision: labels of subpower size, and labels
near the fourth or fifth root. We prove a fixed
power saving away from these ranges on just
one side. The estimate allows quadratic variation
over disjoint boxes, including cuts on the
summands themselves. The proof keeps an arbitrary
coefficient as a single variable in the factor
analysis. This requires using a second-smallest
group and excluding a split with an integer
dilation that need not be prime.

## 1. The physical statement

Take \(N\) a large integer. Write
\(L=1+\log N,\ e(t)=\exp(2\pi i t)\),
and use positive integer labels \(a,b\le(4N)^{1/3}\).
Write \(\lesssim\) for an upper bound with factor
\(O_\epsilon(N^\epsilon)\) for every fixed
\(\epsilon>0\); constants may also depend on fixed
parameters. Let \(\Lambda,\mu,\varphi\) denote
the von Mangoldt, Möbius and Euler totient functions.
Put
\[
 \begin{split}
 \mathfrak S(v)&=\prod_{p\mid v}\frac p{p-1}
       \prod_{p\nmid v}\left(1-\frac1{(p-1)^2}\right),\\
 J_{a,b}(n)&=
 \begin{cases}
  g\mathfrak S(abn/g^3)/(ab)& (a,n)=(b,n)=g=(a,b),\\
  0&\text{otherwise}.
 \end{cases}
 \end{split}                                                       \tag{1}
\]
Products are over primes and parentheses denote
gcd. Use either sign \(s=\pm1\) and real intervals
\(I\subset\{x\in[1,4N]:s(n-x)\in[1,4N]\}\)
with arbitrary endpoint conventions. Set
\[
 D_{a,b}(n,I)=
   \sum_{\substack{ak+s b l=n\\ak\in I\\1\le bl\le4N}}
               \Lambda(k)\Lambda(l)-|I|J_{a,b}(n).               \tag{2}
\]
Here \(|I|\) is length. Either von Mangoldt
weight may instead be \(\log k\) on primes only,
or the corresponding weight on \(l\).
Counts are ordered. Start with any coefficients
\(|u_a|,|v_b|\le1\) fixed across the targets
\(N\le n\le2N\).

**Theorem 1.** With [D],
\[
 \sum_{N\le n\le 2N}\sup_{\mathcal I_n}
       \sum_{I\in\mathcal I_n}
       \left|\sum_{a,b}u_a v_b D_{a,b}(n,I)\right|^2
                       \lesssim N^{19/8},                       \tag{3}
\]
where the family is finite and pairwise disjoint.
For any fixed \(\eta>0\) the right side can be
replaced by \(O_\eta(N^{19/8-\delta})\) for some
\(\delta=\delta(\eta)>0\) if **one** of the two
coefficient lists is supported outside
\[
 \mathcal C_\eta=[1,N^\eta]\ \cup\
       \bigcup_{r=4,5}[N^{1/r-\eta},N^{1/r+\eta}].              \tag{4}
\]
Thus, with that smaller squared cost, we may
restrict both lists to (4) when comparing with
the full sum. This is an upper bound on the
cost of deletion, not a claim that every
remaining band realizes the upper exponent.

Here is the version with extra coordinates.
On a label \(a\) use records with coefficients
\(u_{a,i}\), vectors \(x_{a,i}\) of fixed dimension
and one interval of active target integers per
record. Use a second list \(v_{b,j},y_{b,j}\).
Allow polynomially many records, with total
absolute coefficient per label at most one
(or a fixed power of \(L\tau(a)\), and similarly
on the other side, with \(\tau\) the divisor count).
In each coordinate the distinct values of
\(x_{a,i}+y_{b,j}\) are in \([-CL,CL]\)
with spacing at least \(N^{-C}\), for fixed \(C\).
Use finite families of pairwise disjoint
boxes \(I\times B\), with \(B\) a product of
real intervals. The summand before squaring is
now
\[
        \sum_{a,b}D_{a,b}(n,I)
            \sum_{\substack{i,j\ {\rm active}\\
                       x_{a,i}+y_{b,j}\in B}}u_{a,i}v_{b,j}.      \tag{5}
\]
Both bounds in Theorem 1 hold for the sum of
these squares, with the same support condition
for the second. We can maximize over sign,
weight types and admissible families separately
at each target. The lists, including their
activity intervals, are fixed before this maximum.
For example the extra coordinates can be
\(\log a,\log b,\log(ab),\log(b/a)\).

We first establish the frequency estimate. The
transfer to (2), (3), (5) is in Sections 8–9.
In particular the choice of arbitrary complex
weights does not turn the main term into a
sum of absolute values.

## 2. The frequency statement

Put \(Q=\sqrt N\). All limiting exponents below
are to base \(Q\). On the circle with probability
measure and distance \(\|\cdot\|\) to the integers,
write
\[
 \lambda_Y(x)=\min_{j\ge1}(j+Y\|jx\|),\qquad
 \mathfrak d=\{x : \lambda_N(x)\ge N^{1/3}/10\}.
\]
Use half-open dyads of factor two and intervals
\(I_0,K_0\). Take
\[
 F(x)=\sum_{\substack{a\sim A,\ k\sim P\\
                   k\in I_0,\ ak\in K_0}}
              u_a\Lambda(k)e(akx),\qquad AP\le4N,\quad
       1\le A\le(4N)^{1/3},\qquad K_0\subset[1,4N].             \tag{6}
\]
Coefficients of size \(\lesssim1\) are allowed;
one may normalize their maximum to one.

**Theorem 2.** With [D],
\[
                       \int_{\mathfrak d}|F|^4
                                   \lesssim N^{19/8}.            \tag{7}
\]
If the labels in (6) are outside (4), there is
a fixed power saving in (7). More precisely,
suppose \(1/N\)-separated observations in
\(\mathfrak d\) of number \(R\) have
\(H\le |F|<2H\) and
\[
                      RH^4/N\gtrsim Q^{19/4}                    \tag{8}
\]
along a sequence tending to infinity. On a
sequence \(\lesssim,\gtrsim\) allow factors
\(Q^{o(1)}\). Then the two sides of (8) have
equal exponents, \(AP=Q^{2+o(1)}\), and
every limiting exponent of \(A\) belongs
to \(\{0,2/5,1/2\}\). In the \(2/5\) case
\(H=Q^{7/5+o(1)}\).

The assertion on observations implies both
integral assertions: on a dyadic level a maximal
separated set covers it by intervals of length
\(2/N\), and there are only logarithmically many
levels above one. If every fixed saving fails for
fixed \(\eta\), a sequence meeting (8) exists,
contradicting the fixed distances in (4).

Here are the inputs from Notes 64r1, 79r1 and
80, denoted by [S], [C] and [P]. The local
estimates [S], (7), or [C], (7), apply when
\(P\ge A\), including smaller \(A\) than in
the statement of [S], as in [C], Section 2.
Changing the upper cutoff from \(2N\) to \(4N\)
only changes constants in those estimates.
For later use we describe their application on
the present scale. Put \(X=AP\); at \(h/d+\beta\)
there is a principal term
\(\lesssim X/(q(1+X|\beta|))\), with
\(q=d/(d,h)\). Over all \(h\bmod d\) the remaining
squared errors sum to
\(\lesssim X(A+d(1+X|\beta|))\); integrated on
\([-b,b]\) they sum to \(\lesssim A+d(1+Xb)\)
for \(0<b\le1\). Here \(d\ll N\). The same
estimates hold for the derivative divided by
\(N\), by partial summation. One can increase
\(X\) to \(4N\) in the bounds.

Pass to subsequences for the limiting exponents.
Parseval on coefficients and the additive large
sieve give \(RH^2\lesssim NAP\), since the number
of factorizations costs at most a subpower. Hence
\(H\gtrsim Q^{11/8}\). We must have \(P\ge A\)
for large \(N\), since otherwise the total mass
is \(\lesssim N^{2/3}\). Write
\[
 H=Q^{3/2-v+o(1)},\qquad R=Q^{1+2v-u+o(1)},\qquad
                  AP=Q^{2-c+o(1)} .
\]
The local principal terms cost \(\lesssim N^{2/3}\)
in \(O(1/N)\) neighborhoods of the observations,
by the height condition. Thus [C], (8), gives
\[
 \begin{split}
 &0\le c\le u,\qquad 0\le v\le1/8,\qquad u+2v\le1/4,\\
 &\lambda_N(x)\gtrsim Q^{1-2v},\qquad
  \#\{x:\|jx\|\lesssim W/N\}\lesssim W Q^{-1+2v}
       \quad(1\le j\lesssim W,\ 1\lesssim W\lesssim N).
 \end{split}                                                       \tag{9}
\]
Indeed use a minimizing denominator and Dirichlet
approximation for the height and \(v\ge0\):
\(H^2/N\gtrsim Q^{3/4}\) exceeds \(A\) by a
power. For a nonempty test \(W\gtrsim Q^{3/4}\)
so the integrated local bound and Sobolev at
radius \(1/N\) give the count. All the indicated
subpower enlargements are allowed.

Choose a dyad of denominators of the order
\(\lfloor Q\rfloor\) Farey cells of [Z], Section 2.2,
retaining exponent \(1+2v-u\). If its exponent
is \(r_0\), then \(1-u\le r_0\le1\) by (9),
since the displacement from \(h/d\) in such
a cell is \(O(1/(dQ))\). Also
\(\lambda_N(x)\gtrsim Q^{r_0}\) on them by
the Farey height bound there. Take the unit
phases \(\overline{F(x)}/|F(x)|\) on the retained
observations. A polynomial is called retained
if its sum against these phases has modulus
\(\gtrsim RH\).

## 3. One unexpanded variable

Use Heath-Brown's identity [P], (6), for
\(\Lambda(k)\), with 40 convolutions and
Möbius slots cut at \(Q^{1/16}\).
Its range exceeds \(4N\). The other slots from
this identity are flat or logarithmically
weighted. Keep \(a\) as one atom, **not**
assuming any product structure of \(u_a\).
Keep a retained dyadic box, with the two
interval tests of (6). The length exponents
of the atoms sum to \(2-c\).

We recall the two tests from [C], Sections 3–4,
and [P], Section 4. First, a flat or logarithmic
slot has exponent at most \(5/8\). Before
separating tests, fix the other variables of
product \(h\); the bounds on the slot form
an interval. If its exponent is \(z>5/8\),
geometric summation and partial summation
give at any observation
\[
 \lesssim \sum_{h\lesssim Q^{2-z}}
                        \min(Q^{z+o(1)},1/\|hx\|).
\]
This is smaller than \(H\) by a power. For
example, count \(h\lesssim Q^{2-z}\) with
\(\|hx\|\le b\) by the lattice of
\((h,N(hx-j))\): volume in rank two and the
shortest vector bound in rank one give
\(\lesssim Q^{2-z}b+(Q^{2-z}+Nb)/\lambda_N(x)\).
Summing dyadic \(b\) down to \(Q^{-z-o(1)}\)
costs \(\lesssim Q^{2-z}+N/\lambda_N(x)\),
as required by (9). The arbitrary atom has
exponent at most \(2/3\) without this test.

Second, separate all product and order tests
as in [C], Section 3, by truncated Perron at
half-integers with logarithmic absolute mass
and error below \(Q^{-30}\) per tuple. For
product comparisons use fixed integer bounds
with the half-unit on that side; comparisons
of single variables may use an ordered key on
each variable. The shifts are fixed across the
observations. A retained product exists by the
triangle inequality. Coefficients of any group
of slots are bounded by subpowers by the divisor
bound. For every subset of total exponent
\(p<1+c-2v\), [Z], Lemma 3.2, in the form
[C], (10), gives
\[
    RH^4/N\lesssim
       Q^{5-(p+c)/2}+Q^{5-p-c+2v}+Q^{4+4v-2c}.                 \tag{10}
\]
Its only inputs on the wave after grouping
are retention, the length, divisor bounds and
(9). In particular the new atom is admissible.
Thus for subset exponents the open interval
\[
               (L_0,U)=(1/2-c,1+c-2v)                         \tag{11}
\]
is forbidden. A fixed excess in (8) also excludes
the left endpoint. These tests apply after
any further retained separation preserving
the length. We can always return to the box
before separating tests when refining a slot.

Each atom has exponent at most \(L_0\), since
none reaches \(U\ge3/4\). Merge groups until
no pair sums to at most \(L_0\). Then every
pair sums to at least \(U\), so there are four
or five groups by the total \(2-c\). Ignore
zero exponents when discussing the shape.

* Four groups force \(c=0\) and all groups
  equal \(1/2\). A positive part of a split
  group is at least \(1/2-2v\ge1/4\), by adding
  it to a disjoint group. Thus a split requires
  \(v=1/8,\ u=0\) and gives two atoms of size
  \(1/4\). A fixed excess is excluded by (10).
* If among five groups any one equals \(L_0\),
  the remaining four sum to \(3/2\).
  Thus \(c=0,\ v=1/8,\ u=0\) and all four equal
  \(3/8\). A \(3/8\) group cannot split: a part
  below \(1/4\) could be added to the \(1/2\)
  group. In particular one \(3/8\) group is
  a flat or logarithmic slot independent of
  the arbitrary atom.

The last case is impossible by [C], Sections 5–6,
on the \(3/8\) dilation. To check the use,
refine that slot at the first prime prefix
reaching \(Q^{1/8}\) as in [C], Section 4.
The initial and final pieces have exponents
at most \(1/8,1/4\); the same no-split test
forces the crossing prime to have exponent
\(3/8\). Thus [C], (13), first case, holds with
arbitrary divisor-bounded complementary
coefficients. We have the height hypothesis
there: discard observations of height below
\(Q^{1-\epsilon}\), at most
\(Q^{5/4-2\epsilon+o(1)}\) by (9) for small
fixed \(\epsilon>0\). Their pairing is negligible
by Cauchy and the additive large sieve, since
\(RH^2=Q^{4+o(1)}\). Let \(\epsilon\) decrease
sufficiently slowly. As in [C] we now have
height \(Q^{1+o(1)}\). The full-incidence graph
and repeated-image exclusion for \(3/8\)
there use no other coefficient hypothesis.

The remaining five-group case is treated next.
For four groups the only possible new exponent of
the arbitrary label, beyond \(0,1/2\), is the
split value \(1/4\). Sections 5–7 exclude it.

## 4. A prime outside the arbitrary group

Suppose all five groups have exponents strictly
below \(L_0\). Put
\[
 w=2v-1/5,\qquad \nu=1+2v=6/5+w,\qquad g=1-2v=4/5-w .
\]
Averaging the pair lower bound gives
\(w\ge7c/5\ge0\), and \(u+w\le1/20\).
We use the smaller of the groups **not**
containing the arbitrary variable, resolving
ties so that our choice is among the first two
in nondecreasing order. Denote its exponent by
\(h\). Every group has exponent at least
\((4U-2+c)/3\). Also \(h\le(2-c-U)/3\):
the two smallest sum to at least \(U\), and the
three largest are individually no smaller than
the second.

For a subset of the chosen group of exponent
\(x\le1/4\), adding it to another group stays
strictly below \(U\), hence at most \(L_0\).
The largest of the other groups has size at
least \(U/2\), giving \(x\le1/8\).
A subset of size \(x>1/4\) must instead have
\(x\ge(4U-2+c)/3\) by summing its four tests
against the other groups, each exceeding \(L_0\).
Thus there is a single atom of size \(>1/4\):
otherwise accumulate the atoms until first
exceeding \(1/8\). This atom is flat or
logarithmic. Apply the ordered prefix extraction
of [Z], Section 4.1, stopping at the first
prime making the running product at least
\(Q^{1/7}\). The preceding product and remaining
factor have exponents at most
\(1/7,\ h-1/7\), both below \(1/3\)
since \(h\le5/12\).
Keep the dyad of the old slot and the ordering
and stopping comparisons until separation;
the subset test then forces the crossing prime
to have exponent
\[
 m=2/5+d,\qquad (5c-4w)/3\le d\le(w-2c)/3 .
                                                                    \tag{12}
\]
In particular \(d\) can be **positive**, unlike
in [Z] or [P]. We verify the needed changes.

The result of the extraction is precisely
[Z], (4.2), with observation count \(R\),
height \(H\), prime length \(M=Q^{m+o(1)}\),
bandwidth \(B=N/M\) of exponent \(b=2-m\)
and arbitrary subpower-bounded complementary
coefficients. Indeed the complementary product
has length \(\lesssim B\), and the shift choices
are common to all observed points and all primes.
We summarize the argument of [Z], Sections 4–6,
with the exponents needed here. Its notation
\(a,r,c_0\) is \(m,r_0,c\) in this section.

* The deletions of nonunits and repeated images
  in [Z], Section 4.2, use
  \(2m<r_0,\ 2(r_0-m)<b<2r_0\) and
  \(m-2v-2u\ge1/12\), all valid by (12).
  Thus one can select a level with parameter
  \(0\le\sigma\le u\), having
  \(Q^{\nu-u+m-\sigma+o(1)}\) incidences of
  observations and prime labels reaching at
  most \(Q^{\nu-2\sigma+o(1)}\) cells at
  resolution \(1/B\), by [Z], (4.3)–(4.5).
* In the graph of [Z], (5.1)–(5.6), use
  \(0\le\pi_0\le\sigma,\ 0\le e_0\le u-\pi_0\),
  \(\xi\ge0\) as there. The Fejér count (5.4)
  incurs the loss \(\lambda=(2d+w-2\sigma)_+\).
  This is where the choice of the second group
  matters. Use \(\lambda\le5w/3\) rather than
  \(\lambda\le w\). The graph has minimum degree
  \(\gtrsim Q^{2m-H_G}\) and order
  \(\lesssim Q^{z_*-2H_G}\), with
\[
 \begin{split}
 H_G&=2(u-e_0)+2\sigma-3\pi_0-\xi+\lambda
                      \le1/5-7w/3,\\
 z_*&=\nu+2u+4\sigma-3e_0-4\pi_0-\xi+2\lambda
                      \le3/2-5w/3 .
 \end{split}                                                       \tag{13}
\]
  The repeated-label exclusions use
  \(m-2u-\lambda>\sigma\) and \(H_G+\sigma<m\),
  both strict. The lift uses \(2m<2\)
  and (9), as before.
* The two-step path count needs \(z_*<4m\)
  for many paths and \(z_*<b\) for the plane
  and lift tests, **not** \(4m\le b\).
  Indeed \(z_*<b\) is immediate. For
  \(\lambda=0\), \(z_*-4m\le-2/5+6u+19w/3<0\);
  otherwise substitution gives
  \(z_*-4m\le-2/5+2u+3w<0\).
  Hence [Z], (6.2)–(6.5), hold; (6.6) costs
  at most exponent \(3/5\), since
  \(z_*-r_0\le.55,\ 2z_*-2-m\le.6\).
  There are boundedly many prime divisors
  of size \(M\) in one denominator. The two
  losses of Section 6.3 there have relative
  exponents at most \(2H_G+.6-g-m\) and
  \(2H_G+(-d)_+-g\), both negative. In the
  latter we have used \(1+Q^{-d}\), necessary
  when \(d>0\). The common-prime exclusion in
  the rotation lemma still has
  \(z_*-6/5-m\le-1/30\).
* The last two relative exponents in [Z],
  Section 6.6, are therefore bounded by
\[
 \begin{split}
 H_G-g/2+3/20 &\le-1/20,\\
 H_G-g/2+2z_*-2-2m&\le-5w/2 .
 \end{split}                                                       \tag{14}
\]
  For the second use \(d\ge-4w/3\) in (12) and
  (13). If \(w>0\), both save a fixed power,
  a contradiction. If \(w=0\) and \(u<1/20\),
  the second is again strictly negative by
  (13) before bounding \(u\).

Accordingly \(c=w=0,\ u=1/20\). All five
groups equal \(2/5\); the subset argument
applies within each, now forcing a single
positive atom of size \(2/5\), even in the
arbitrary group (without refining that atom).
There is no fixed excess in (8).
This gives the asserted height if the arbitrary
atom has exponent \(2/5\).

## 5. The mixed split

Assume now the four-group case with the
arbitrary label an atom of exponent \(1/4\).
In the same group the other \(1/4\) atom
is flat or logarithmic. The other positive
atoms are flat or logarithmic of size \(1/2\)
or \(1/4\). Extract one prime from the partner
of the arbitrary atom, stopping at \(Q^{1/8}\).
By (11) all positive pieces in the split
group must have size at least \(1/4\) after
refinement, so the crossing prime has exponent
\(1/4\). As in Section 3 the observations may
be required to satisfy
\[
   \lambda_N(x)=Q^{1+o(1)},\qquad
   R=Q^{5/4+o(1)},\quad H=Q^{11/8+o(1)} .                        \tag{15}
\]

We work without twists on the remaining flat
slots, as in [P], Section 6. To see this, the
refined dyadic box prior to separation can
first be chosen with retained pairing, keeping
all product tests. Separation was only needed
to identify the possible exponents. Fix the
subpower variables, including all Möbius slots,
with subpower loss. The order and stopping
conditions now just restrict the crossing prime.
For every positive-exponent variable in its
dyad of length parameter \(V\), subdivide into
\(O(D)\) intervals of length \(O(V/D)\).
Here \(D=Q^{o(1)}\) tends to infinity.
Discard boxes crossing a product boundary;
there are \(\lesssim N/D\) tuples lost by
fixing all but one positive-exponent variable
in each nonconstant product test. The coefficient
square sum for the errors is \(\lesssim N/D\)
by divisor multiplicity, with losses independent
of \(D\). Hence their pairing costs
\(\lesssim RH/\sqrt D\) by (15) and the additive
large sieve. Choose \(D\) subpower large enough,
then retain one rectangle. Logarithms split as
sums. This gives, with primes \(p\sim M\) and
**integers** \(t\sim M'\), both lengths of
exponent \(1/4\),
\[
 \begin{split}
  RH&\lesssim\sum_{x,p}|C(px)|,\qquad
    C(y)=\sum_{t\sim M'} u'_t C_2(ty),\\
  C_2(z)&=\sum_{m_1,\ldots,m_j}
                    \prod_i b_i(m_i)e(d m_1\cdots m_j z).
 \end{split}                                                       \tag{16}
\]
Here \(|u'_t|\lesssim1,\ d\) is a fixed
subpower integer, and the \(m_i\) are the
remaining independent flat or logarithmic
slots restricted to intervals in their dyads,
with the indicated ordinary or logarithmic
weights. Their exponents sum to \(3/2\).

**Local estimates for (16).** For \(C_2\) use
[P], (15), with nominal length \(Y_2=Q^{3/2+o(1)}\).
For \(C\) put \(Y_1=M'Y_2\), of exponent \(7/4\).
Use the following variant at \(h/s+\beta\),
\(q=s/(s,h),\ T=1+Y_1|\beta|\):
\[
 \begin{split}
 |{\rm main}|&\lesssim Y_1/(qT)+\sqrt{Y_1},\\
 \sum_{h\bmod s}|{\rm err}|^2
             &\lesssim Y_1(M'+sT),\\
 \sum_{h\bmod s}\int_{-b}^b|{\rm err}|^2\,d\beta
             &\lesssim M'+s(1+Y_1 b).
 \end{split}                                                       \tag{17}
\]
The estimates include derivatives divided by
\(Y_1\), and \(0<b\le1\).

Here are the details of the change from [P],
Section 7. On each gcd piece write \(t=g_0 t'\),
\(m_i=g_i m'_i\) using their gcds with \(s\).
Put \(G=d\prod_{i\ge0}g_i,\ s'=s/(s,G)\),
\(q'=q/(q,G),\ Y'=Y_1/G,\ A'=M'/g_0\),
and write \(V_i'\) for the flat length parameter
divided by \(g_i\). Use the character expansion
on units modulo \(s'\) with squared orthogonality
factor \(s/\varphi(s')\). As in [P], (16),
split each flat polynomial in the Mellin variable
\(w\) into an error \(\lesssim\sqrt{V_i'}\)
and a principal integral
\(\lesssim V_i'/(1+|w|)\). Leave the polynomial
\(A_\chi(w)\) of the \(t'\)-slot intact.
Over characters modulo \(s'\) and
\(|w|\ll T_1\), \(T_1\ge1\), its squared
integral sums to
\(\lesssim (A'+s'T_1)A'\) by the hybrid estimate
[S], (10), or direct integration and residue
orthogonality. All cutoff and gcd tests are
in its coefficients.

Take for the error the product using no principal
integral. The squared bound is, up to subpowers,
\[
       (s/s')(Y'/A')(A'+s'T) A'
            =(s/s')Y'(A'+s'T)
            \le Y_1(M'+sT).
\]
Here \((s/s')Y'\le Y_1\), since
\(s/s'=(s,G)\le G\); also
\(A'\le M'\) and \(s'\le s\).
Indeed the smooth cutoff times the additive
phase of the total product has a Mellin kernel
with squared integral \(O(1)\), effectively
on \(|w|\ll T\) with rapid tails. The associated
map into the variable \(Y_1\beta\) is bounded
on \(L^2\) by ordinary and Mellin Plancherel.
Thus for the integrated estimate replace
\(T\) by \(1+Y_1b\) and divide by \(Y_1\).
These are exactly the kernel properties in
[P], Section 7, also for a normalized derivative.

The principal character has coefficient
\(\lesssim1/q'\). Bound its arbitrary polynomial
trivially by \(\lesssim A'\). Two or more
principal integrals give \(\lesssim Y_1/(qT)\);
one gives
\[
       \lesssim\frac{\sqrt{Y'A'\max_i V_i'}}{q'\sqrt T}
         \lesssim\sqrt{\frac{Y_1 M'\max_i V_i}{qT}} .
\]
These use the same kernel bound \(O(T^{-1/2})\)
at \(|w|\asymp T\) with rapid tails, and
\(Gq'\ge q\). Since \(M'\max V_i\lesssim
Q^{3/4}\lesssim\sqrt{Y_1}\), the last bound
is admissible in (17), splitting at
\(qT=\sqrt{Y_1}\). This proves (17).
The extra \(M'\) in its errors is below the
budgets at which we use the local count.

## 6. Sampling with integer dilations

We detail how to use [C], Sections 5–6, despite
having only one prime dilation. In the notation of
[C], (14)–(15), the full-incidence exclusion holds
in the last two rows of that table even with
**integer** labels. We give the modifications
for clarity.

Write \(Y=Q^{b+o(1)}\), dilation size
\(M_0=Q^{1/4+o(1)}\), \(B=Y/M_0\).
There are \(Q^{\nu+o(1)}\) observations
separated at scale \(1/Y\) up to subpowers,
of height \(\lambda_Y\gtrsim Q^{b/2}\).
Use the count
\[
 \#\{x:\|jx\|\lesssim W/Y\}\lesssim W Q^{-(b-\nu)}
                 \quad(1\le j\lesssim W\lesssim Q^\nu).         \tag{18}
\]
Take \((b,\nu)=(2,5/4)\) or
\((7/4,5/4-2\sigma)\), \(0<\sigma\le3/16\)
in the latter case. Full incidence would mean
\(\gtrsim Q^\nu M_0\) pairs \((x,p)\)
with \(p\sim M_0\) now integral and \(px\) landing
in a list of \(\lesssim Q^\nu\) cells of the
partition into \(\lceil B\rceil\) equal intervals.

The Fejér second moment [C], (16), holds with
all these labels and on every subset of observations:
nonzero frequencies \(kp\) have subpower
multiplicity by divisors. Thus as there retain
full incidence with multiplicities
\(n_{y,p}\lesssim1\) at a center and label.
Count walks \((p,x,s)\) with two incident labels,
and pair on \(p\) and the center of \(sx\).
Cauchy gives \(\gtrsim Q^\nu M_0^3\) pairs of
walks. We may require that the two last labels
\(s,t\) have gcd of subpower size. Indeed,
at fixed \(p\) and center there are
\(\lesssim M_0^2/D\) pairs with \((s,t)\ge D\),
by summing over their possible common divisors
and using the multiplicity bound. First take
\(D=Q^\epsilon\), then let \(\epsilon\) decrease
slowly. This also excludes equal last labels.

As in [C], (17), the records consisting of
\(s,t\) and the two centers at \(p\) number
\(\lesssim Q^\nu M_0^2\) by Fejér and the
dual large sieve, using \(\nu+1/2\le b\).
Multiplicity at prescribed \(p\) and record is
\(\lesssim1\) by the two bounds on \(n_{y,p}\).
Pairing again, then fixing \(s,t\) and pruning
as there, gives a nonempty graph with at most
\(Q^{\nu+o(1)}\) vertices and minimum outdegree
\(\gtrsim M_0^2\). Vertices are observation pairs
sharing a center at \(s,t\); edges have two
labels \(p,p'\) and coincide at the two moving
centers, as in [C], (18). For a given vertex
and two edge labels the number of possible
terminals is \(\lesssim1\), again by multiplicity.
We use paths of length three with all six edge
labels pairwise of gcd at most \(Q^{o(1)}\).
Indeed at any step the label pairs with mutual
gcd \(\ge Q^\epsilon\), or sharing such a gcd
with any previously chosen label, number
\(\lesssim M_0^2 Q^{-\epsilon}\), by the divisor
bound. A slowly decreasing exponent suffices.

For the lift let \(c_0=(s,t)\lesssim1\).
Replace \(s,t\) by \(s/c_0,t/c_0\) and both
observations by their multiples by \(c_0\)
on the circle. The shared center is unchanged.
The coprime lift of [C], (18), now works at
bandwidth \(\mathcal A=Bst/c_0^2\).
Its projection to the first observation is
\[
       \|c_0 x_1-(t/c_0)\xi_x\|\lesssim1/Y,\qquad
       \lambda_{\mathcal A}(\xi_x)\gtrsim Q^{b/2}.
\]
Indeed to test \(\lambda_Y(x_1)\) multiply the
denominator by \(c_0\). An interval of length
\(O(1/\mathcal A)\) contains \(\lesssim1\)
lifts counting vertices by the two projections;
each has at most \(c_0\) aliases up to the
spacing loss. The edge test
\(\|p\xi_x-p'\xi_z\|\lesssim M_0/\mathcal A\)
follows by exact cross multiplication as in
[C], since the two projection errors before
dividing by the fixed labels are
\(\lesssim1/B\), including the extra \(c_0\).
All common subpower enlargements here are harmless.

In the path argument [C], (19), the two products
\(U,V\asymp M_0^3\) have gcd \(\lesssim1\).
Given the endpoints and products the number of
paths stays \(\lesssim1\): factorizations cost
a subpower, and two possible lifts at position
\(i=1,2\) differ by a number whose multiples
by the first \(i\) second labels and the final
\(3-i\) first labels are near integers within
\(\lesssim M_0^i/\mathcal A,\lesssim
 M_0^{3-i}/\mathcal A\) respectively. Cross
multiplication is exact; division now leaves
at most a subpower of possible rational translates
at resolution \(Q^{o(1)}/\mathcal A\), by the
gcd bound. For fixed start select dyadic path
multiplicity \(D_0\) retaining
\(\gtrsim M_0^6\) paths; \(Z=M_0^6/D_0\lesssim Q^\nu\).
The multiplicity grows by a power. A common
line of product pairs costs only a subpower
by the same gcd bound. The plane conclusion
[C], (21), therefore holds unchanged, since
rank three would imply \(D_0\lesssim M_0^9/
\mathcal A\), and \(\nu+1/2<b\).
It gives a common positive denominator
\(\lesssim Z\), with both errors
\(\lesssim Z/\mathcal A\). For the initial lift
there are \(\lesssim Z^2/\mathcal A+Z Q^{-b/2}\)
denominators. For each, (18) at the first
projection, with denominator multiplied by
\(c_0\), allows \(\lesssim ZQ^{-(b-\nu)}\)
terminal vertices: the first observation fixes
the center and the second has subpower
multiplicity. This contradicts the path count
since
\[
       \max(2\nu-b-1/4,\nu-b/2)<b-\nu .
\]
This proves the stated extension of the graph test.

Now use the sampling selection [C], (22)–(23).
For input length \(Y\), count \(Q^{\nu+o(1)}\)
and height \(H_*\) with
\(Q^\nu H_*^2=Y^2 Q^{o(1)}\), the sum of
absolute samples over all observations and
labels is assumed \(\gtrsim Q^\nu H_*\).
On a retained dyadic level of height
\(F_1=H_* Q^{\sigma+o(1)}/M_0\), \(\sigma\ge0\),
the occupied cells number \(\lesssim Q^{\nu-2\sigma}\)
by the additive large sieve. The incidence count
is \(\gtrsim Q^{\nu+1/4-\sigma}\).
Both exponents are exact by Cauchy and the
Fejér second moment above, as in [C].
The same truncations give at most
\(Q^{\sigma+o(1)}\) preimages per label and
center, at most \(Q^{1/4-\sigma+o(1)}\) labels
per observation, and
\(Q^{1/4+\sigma+o(1)}\) preimages per surviving
center over all labels. For the per-observation
bound use the second moment on the subset of
large degrees, just as in [C]. We can delete
incidences of strictly smaller exponent before
the last center truncation. This selection
works also for integer labels. The case
\(\sigma=0\) is excluded under the graph
hypotheses just proved.

## 7. A prime followed by an arbitrary integer

Apply the selection first to (16), (15),
with prime labels \(p\). At the reached points
\(y=px\), \(\lambda_{Y_1}(y)\gtrsim Q^{3/4}\)
by projection. In (17) the main term is
\(\lesssim Q\), below the selected level
\(F_1=Q^{9/8+\sigma+o(1)}\).
At a minimizing denominator the pointwise
error bound thus gives \(F_1\lesssim Q^{21/16}\).
By Section 6,
\[
                       0<\sigma\le3/16 .                       \tag{19}
\]

As in [C], Section 6, choose reduced fractions
\(c/q\) for the original points with
\(q=Q^{1+o(1)}\), \(\|x-c/q\|\ll1/N\).
Indeed use Dirichlet up to
\(\lceil4Q^{1+\epsilon(Q)}\rceil\)
with \(\lambda_N(x)\ge Q^{1-\epsilon(Q)}\)
uniformly and \(\epsilon(Q)\to0^+\).
There are \(O(1)\) points per fraction,
\(\lesssim Q^{1/4}\) per denominator by (9).
Delete \(p\mid q\), costing \(O(R)\) pairs,
negligible by (19). We impose also the
multiplicity restriction
\[
 \#\{(x,p)\text{ retained at a given }
               (q,pc\bmod q)\}\lesssim Q^\sigma .               \tag{20}
\]
Indeed the second moment over all input pairs
with \(p\nmid q\) is \(\lesssim Q^{3/2}\),
as in [C], (24): distinct numerators allow
only one ratio of distinct primes by the
determinant bound \(O(M^2)<q\).
Thus (20) is available by truncation at
\(Q^{\sigma+o(1)}\), making the losses
negligible before the final center selection.

Keep one sample from each surviving first cell,
passing to a separated color. There are
\(Q^{\nu'+o(1)}\) samples with
\(\nu'=5/4-2\sigma\). The local count from
(17) gives (18) with \(b=7/4,\ \nu=\nu'\).
Indeed a nonempty test has \(W\gtrsim Q^{3/4}\),
so \(M'\) is absorbed, the main term is below
the level by a power on the sampling intervals,
and local Sobolev gives
\(\lesssim Y_1 W/F_1^2\) samples. Summing over
denominators with budget \(Q^{7/8-\epsilon}\)
discards at most \(\lesssim Q^{\nu'-2\epsilon}\)
points of such low height. Thus we may impose
\(\lambda_{Y_1}(y)\gtrsim Q^{7/8}\) by a
slowly decreasing slack. At each remaining
sample \(\sum_t|C_2(ty)|\gtrsim F_1\).
Apply Section 6 again with the integer labels
\(t\) and level parameter \(\tau\).
The terminal level \(Q^{7/8+\sigma+\tau+o(1)}\)
is \(\lesssim Q^{9/8}\) by [P], (15), at length
\(Y_2\), since \(\lambda_{Y_2}(ty)\gtrsim Q^{5/8}\)
and the principal terms cost \(\lesssim Q^{7/8}\).
Hence
\[
                    0<\tau\le1/4-\sigma<1/4 .                   \tag{21}
\]

Lift each retained second incidence through
**all** first preimages of its sampled cell.
We obtain \(Q^{7/4-\sigma-\tau+o(1)}\) triples
\((x,p,t)\), since there are
\(Q^{5/4-2\sigma+1/4-\tau+o(1)}\) second
incidences and \(Q^{1/4+\sigma+o(1)}\) first
preimages per cell. Two details replace
the second prime in [C].

First we may require \((t,q)\lesssim1\).
At any fixed second incidence with label \(t\),
all its first preimages give reduced fractions
\(pc/q\bmod1\) within distance
\(Q^{-7/4+o(1)}\) of the sample. Those with
denominators divisible by \(d\mid t\) have
mutual spacing at least \(dQ^{-2-o(1)}\) when
distinct, by the common divisor. By (20)
the number of preimages for this \(d\) is
\[
                 \lesssim Q^\sigma(1+Q^{1/4}/d).
\]
Thus divisors \(d\ge Q^\epsilon\) cost a power
for fixed small \(\epsilon>0\), uniformly in
the second incidence. Let \(\epsilon\) decrease
slowly. This selection is made **after** lifting.

Second, for any fixed \(q,p\), let \(\mathcal H\)
be the set of observed numerators at this first
prime and denominator. We have
\(|\mathcal H|\lesssim Q^{1/4}\).
With the preceding gcd restriction the number of
solutions of
\[
        t c\equiv t'c'\pmod q,\qquad
           c,c'\in\mathcal H,\quad t,t'\sim M'                 \tag{22}
\]
is \(\lesssim M'|\mathcal H|\). In fact the two
gcds with \(q\) must agree, say they equal \(d\).
Divide by \(d\) and work on the units modulo
\(q'=q/d=Q^{1+o(1)}\). The numerator list may
gain multiplicity at most \(d\lesssim1\).
The second variables now run through the units
in the interval \([M'/d,2M'/d)\), enlarging
to the full interval of units for this upper
bound. By character orthogonality the principal
contribution is \(\lesssim M'^2|\mathcal H|^2/q'\).
Every nonprincipal character sum over that
interval costs \(\lesssim\sqrt{M'}\) by [D]
and the flat Perron estimate [P], Section 7.
Orthogonality on the numerator list gives
\(\lesssim M'|\mathcal H|\) for the rest.
Sum over divisors. This proves (22), including
when \(\mathcal H\) is very small.

Map the retained triples to
\((q,j)\), \(j=ptc\bmod q\).
The fraction \(j/q\) is within \(Q^{-3/2+o(1)}\)
of a terminal center, by multiplying the
original error and the first cell width by
the respective dilations. It has gcd with its
denominator of size \(\lesssim1\) in this
presentation. Thus each terminal neighborhood
has \(\lesssim Q^{1/2}\) possible pairs
\((q,j)\), by spacing of distinct fractions
and subpower repetition after reduction.
There are \(\lesssim Q^{5/4-2\sigma-2\tau}\)
terminal centers. Consequently for the fiber
sizes \(m_{q,j}\), Cauchy gives
\[
                     \sum_{q,j}m_{q,j}^2\gtrsim Q^{7/4}.        \tag{23}
\]
We bound this count of ordered pairs of triples.

* Equal first primes cost \(\lesssim Q^{7/4-\sigma}\)
  by (22), since \(\sum_{q,p}|\mathcal H|
  \lesssim Q^{3/2-\sigma}\) and the original
  observation multiplicities are bounded.
* At a prescribed fiber and prescribed \(t'\),
  the possible first pairs of the second
  triple number \(\lesssim Q^\sigma\), since
  \((t',q)\lesssim1\) and (20) holds.
  Hence \(p\mid t'\) costs
  \(\lesssim Q^{7/4-\tau}\), as \(M'/M\lesssim1\).
  Treat \(p'\mid t\) by reversal.
  Also \((t,t')>Q^{1/4-\epsilon}\) costs
  \(\lesssim Q^{7/4-\tau+\epsilon}\), since
  each \(t\) has \(\lesssim Q^\epsilon\) such
  partners, by its divisors. Fix
  \(0<\epsilon<\tau\).
* For the rest fix \(q,c,c'\). The two products
  \(U_1=pt,\ U_2=p't'\) have gcd
  at most \(Q^{1/4-\epsilon}\) and satisfy
  \(U_1c\equiv U_2 c'\bmod q\).
  This rank-two congruence lattice has covolume
  \(q\). In a box of side \(Q^{1/2+o(1)}\)
  the full-rank count is \(\lesssim1\), while
  on a line through zero there are at most
  \(Q^{1/4-\epsilon}\) permitted positive
  multiples of its primitive integer direction.
  Factorizations cost subpowers.
  There are \(\lesssim Q^{3/2}\) choices of
  \(q,c,c'\).

Every contribution is smaller than (23) by
a fixed power. This excludes the mixed split
and completes Theorem 2.

## 8. A finite rational model

We give the physical transfer, including cuts,
to specify the main term and its accuracy.
We use the finite, undamped version of the
rational model comparison from the earlier
working Note 36. First take fixed label weights
of size \(\lesssim1\) and von Mangoldt weights.
Put \(Z=\lfloor N^{1/3}\rfloor\). For the first
side use
\[
 \begin{split}
 F(x)&=\sum_{ak\le4N} u_a\Lambda(k)e(akx),\qquad
 U(x)=\sum_{m=1}^{4N} e(mx),\\
 b_q&=\sum_a\frac{u_a}a
           \frac{\mu(q/(q,a))}{\varphi(q/(q,a))},\qquad
 M_t(x)=b_q U(x-t),\\
 M&=\sum_t M_t,\qquad R=F-M,
 \end{split}                                                       \tag{24}
\]
with \(t=h/q\bmod1\) running over reduced
fractions of denominator at most \(Z\), including
zero with denominator one. For the second side
use primes on the symbols, e.g. \(F',b'_q,R'\);
a function evaluated at \(sx\) uses the written
sign, **not** conjugation of the coefficients.
Let \(K(x)=N/(1+N\|x\|),\ K_t(x)=K(x-t)\).
We have for \(q\le Z,\ 1/N\le b\le1/2\)
\[
 \begin{split}
 |b_q|&\ll_\epsilon N^\epsilon q^{-1+\epsilon}
                  \quad\text{also for all }q>Z,\\
 \sum_{h\bmod q}^{*}\int_{-b}^b
      |F(h/q+\beta)-b_q U(\beta)|^2\,d\beta
                   &\lesssim N^{1/3}+q(1+Nb).
 \end{split}                                                       \tag{25}
\]
On \(|\beta|\le1/2\) the analogous pointwise
sum over numerators is
\(\lesssim N(N^{1/3}+q(1+N|\beta|))\).
The first bound follows by summing \((q,a)/a\)
over the labels using divisors of \(q\).

For the others, sum the local calculation [S],
Section 2, over the dyads of (6). For clarity,
when \(P<A\) keep the character calculation:
the omitted powers at nonunits cost
\(\lesssim A\) per numerator, hence at most
\(\lesssim qN\) in squared sum and
\(\lesssim qNb\) after integration. The
character errors cost
\(\lesssim X(A+q(1+X|\beta|))\) in squared sum
and \(\lesssim A+q(1+Xb)\) after integration
by the same hybrid bound; \(P\ge A\) was used
there for absorbing the nonunits into the
dyadic estimate, not for these character errors.
Equivalently, in a group \(g=(a,q)\) the short
mean square costs
\(\lesssim(A/g+(q/g)T)A/g\), the long
twisted error costs \(\lesssim\sqrt P\)
per character, and orthogonality costs
\(\lesssim g\); take \(T=1+X|\beta|\)
or \(1+Xb\) with division by \(X\) in the
integrated estimate. These use [S], (8)–(10).

The principal integral for a given \(a\)
is over the long coordinate with phase
\(e(a\beta y)\) and coefficient
\(u_a\mu(q/(q,a))/\varphi(q/(q,a))\).
Moving the outer half-integer endpoints to
0 and \(4N/a\) costs \(O(1)\) per label before
weights; equivalently the smoothed half-unit
product cut of [S] differs only in such a
bounded end segment. On changing variable this
leaves \(b_q\int_0^{4N}e(\beta y)\,dy\),
differing from \(b_q U(\beta)\) by \(O(|b_q|)\)
by the geometric formula on this range.
These changes fit (25) as for the omitted
nonunits.

Parseval gives
\(\int(|F|^2+|M|^2+|R|^2)+
 \sum_t\int|M_t|^2\lesssim N\):
for \(M\) use
\(\sum_{q\le Z}|b_q|(q,m)\lesssim1\)
at each integer \(m\) in the range by the
Ramanujan sum bound. Also
\[
           |M_t|\lesssim K_t/q,\quad
           K*K\lesssim K,\quad K^2*K\lesssim NK,               \tag{26}
\]
with circle convolution and logarithms absorbed.
At any point, choose a center \(t=h/q\)
minimizing \(q\|x-t\|\). Then
\(\sum_{u\ne t}|M_u(x)|\lesssim Z\),
also for the sum on any subset with its own
minimizer. Indeed for \(u\ne t\) of denominator
\(r\) spacing gives \(r\|x-u\|\ge1/(2Z)\).
Within each denominator dyad use this at the
nearest remaining point and harmonic summation
with spacing \(\gg r^{-2}\) for the rest.
In particular
\[
           |M|^2\lesssim Z^2+\sum_t K_t^2/q_t^2                 \tag{27}
\]
with \(q_t\) the denominator, also on subsets.

We record two consequences. First
\[
 \sum_t\frac N{q_t^2}\int K_t
            (|R|^2+|M-M_t|^2)\lesssim N^{7/3}.                  \tag{28}
\]
For \(F-M_t\) this follows by dyadic summation
of (25) with weight \(K_t\), costing in total
\(\lesssim N^2\sum_{q\le Z}(N^{1/3}+q)/q^2\).
For \(M-M_t\) use (27) without \(t\).
The constant part costs \(\lesssim NZ^2\);
the rest costs by (26)
\[
  \lesssim N^2\sum_{t\ne u}
             \frac1{q_t^2 q_u^2\|t-u\|}\lesssim N^2 .
\]
At fixed denominators \(q,r\), allow all
numerator pairs of unequal fractions: each
nonzero residue modulo their lcm occurs
\((q,r)\) times in the difference, giving
reciprocal-distance sum \(O(qrL)\).

Second, writing \(\mathfrak m\) for the
complement of the disjoint arcs of radii
\(Z/(qN)\) at these centers, we have
\[
              \int|R-{\bf1}_{\mathfrak m}F|^4
                                    \lesssim N^{7/3}.           \tag{29}
\]
On \(\mathfrak m\), for \(M\) sum the fourth
powers of the nearest terms with the omitted
radii, costing
\(\lesssim N^3\sum_{q\le Z}q^{-3}(q/Z)^3
 \lesssim N^3/Z^2\), and bound the rest by
\(\lesssim Z\) pointwise. On a removed arc its
center is the minimizer by spacing for large
\(N\). For \(F-M_t\) square the pointwise
second moment after (25) and integrate,
costing \(\lesssim N Z^3\) over all the arcs;
the other centers again cost \(\lesssim Z\)
pointwise. This proves (29).
Since \(\mathfrak m\subset\mathfrak d\),
Theorem 2 over the dyads gives
\(\int|R|^4\lesssim N^{19/8}\), with the
strict saving under (4) on its side.

## 9. Physical intervals and simultaneous records

For each dyadic integer \(1\le D\le8N\), take
all aligned blocks \(J=[jD,(j+1)D)\). Denote
by \(T_J\) the restriction in integer frequencies
of a polynomial \(T\) to \(J\). We have
\[
 \sum_J |T_J|^2\lesssim K*|T|^2,\qquad
 \sum_J\int|T_J|^2=\int|T|^2 .                                  \tag{30}
\]
Indeed take \(D_D(y)=\sum_{0\le k<D}e(ky)\);
the block values at \(x\) are integrals of
\(T(x-y)D_D(y)e(jDy)\). Periodize in \(y\)
to \([0,1/D)\), then use Parseval there, with
factor \(1/D\) multiplying the squared integral
norm. At each \(y\) Cauchy costs
\(\sum_{0\le k<D}|D_D(y+k/D)|\ll DL\)
with one kernel factor left on \(|T|^2\).
Use \(|D_D|\ll K\).

Write \(T^s(x)=T(sx)\). For a center \(t\) put
\(V_t=(M'_{s t})^s\), so
\(|V_t|\lesssim K_t/q_t\). With
\(V=\sum_t V_t=(M')^s\) the quadratic comparison is
\[
 \sum_J\int
 \left| F_J(F')^s-\sum_t(M_t)_J V_t-R_J(R')^s\right|^2
                         \lesssim N^{7/3} .                     \tag{31}
\]
For the cross products \(R_J V,\ M_J(R')^s\)
use (30), self-adjointness of convolution by
\(K\), and (26)–(28) on the two lists. Indeed
the squared cost is bounded up to subpowers by
\[
       Z^2\int|R|^2+
           \sum_t\frac N{q_t^2}\int K_t|R|^2
\]
or by the corresponding bound with \(R'\).
For the difference of the model products choose
the minimizing \(t\) from Section 8 separately at
each \(x\). The difference is
\[
 M_J(V-V_t)+(M-M_t)_J V_t-\sum_{u\ne t}(M_u)_J V_u .
\]
Since \(\sum_{u\ne t}|V_u|\lesssim Z\), the
first and last terms have squared cost
\(\lesssim Z^2 N\) by (30) and Parseval.
For the middle term sum over all \(t\) **after**
squaring. By (30) and (26) the cost is
\(\lesssim\sum_t (N/q_t^2)\int K_t|M-M_t|^2\).
This proves (31). The remaining product satisfies
\[
       \sum_J\int|R_J(R')^s|^2
         \lesssim
         \left(\int|R|^4\int|R'|^4\right)^{1/2}                 \tag{32}
\]
by (30), Cauchy and \(\int K\ll L\). Thus the
squared bound for the difference of the first
two products in (31) is \(\lesssim N^{19/8}\),
strictly smaller by a power under (4) on either
side, since \(7/3<19/8\).

Use Bessel to sum the squared coefficients at all
\(N\le n\le2N\). In the diagonal model the
phases are \(e(-tm)e(-s t m')=e(-tn)\) for
\(m+s m'=n\). Its coefficient is the number
of integers \(m\in J\cap[1,4N]\) with
\(s(n-m)\in[1,4N]\), times
\[
                \sum_{q\le Z} c_q(n)b_q b'_q,                  \tag{33}
\]
where \(c_q(n)=\sum_{h\bmod q}^*e(hn/q)\).
The tail to infinity is \(\lesssim 1/Z\) by
(25), \(|c_q(n)|\le(q,n)\) and summing
\(\sum_{d\mid n}\sum_{q>Z,\ d\mid q}d q^{-2+2\epsilon}
 \ll_\epsilon \tau(n) Z^{-1+2\epsilon}\) for
small \(\epsilon>0\). At each \(n\) the block
counts sum to at most \(4N\), so completion costs
at most \(\lesssim N^3/Z^2\) in total square.

Expanding the two \(b_q\)'s in the completed
series gives \(\sum_{a,b} u_a v_b J_{a,b}(n)\).
To see this fix \(p\), and write
\(A_0\le B_0\) for the two label valuations
in sorted order and \(t_0\) for that of \(n\).
Before dividing by \(ab\), the contribution
at \(p\) is
\[
 p^{A_0}{\bf1}_{t_0\ge A_0}+
    c_{p^{A_0+1}}(n)
    \begin{cases}
      (p-1)^{-2}& A_0=B_0,\\
      -(p-1)^{-1}& A_0<B_0 .
    \end{cases}
\]
The Ramanujan sum here takes the values
\(0,-p^{A_0},p^{A_0}(p-1)\) as \(t_0\)
is below, equal to or above \(A_0\).
This proves (1), including the parity factor.
In particular \(\sum_{a,b}J_{a,b}(n)\lesssim1\)
by taking unit weights and the absolute bounds
for (33) including its tail.

We spell out why the variation and record
extensions cost no fixed power. First use
the integer count in \(I\) in place of \(|I|\)
in (2). Split the integers of each \(I\) into
aligned dyadic blocks, at most two at each
length. At a fixed length it suffices by Cauchy
to sum over the resulting \((n,J,B)\) with
**disjoint** label boxes for each fixed \(n,J\).
Indeed distinct original product boxes yielding
the same block share an integer of the first
coordinate, so must have disjoint label boxes.
Each block used is entirely admissible on its
integer points, hence its count agrees with
the one in (33).

For the records follow [S], Section 6. First
use a common twist \(\exp(iu\cdot(x_{a,i}+y_{b,j}))\)
instead of a label box, with arbitrary real \(u\).
Both endpoints of each activity interval are
handled by the binary comparison multiplier:
rank the record and target keys with the required
ordering of ties and split according to the
first unequal bit. Equality of preceding prefixes
is the expectation of the product of two signs
from a common independent fair sign list indexed by
these prefixes. Thus each test is a logarithmic
sum of averages of separated bounded multipliers.
At fixed choices absorb the record multipliers
and twists in the label coefficients and keep
the bounded target multiplier outside. The
previous squared bounds, summed over \(n,J\),
still apply by Minkowski.

For simultaneous boxes use dual scalars with
\(\sum_{n,J,B}|z_{n,J,B}|^2=1\) globally.
In each coordinate replace the sorted distinct
list points by half-open cells using adjacent
midpoints, with outer gaps one. Replace each box
by the product \(B^*\) of its intervals of cells,
omitting empty boxes. Disjointness is preserved
for each \(n,J\), since an intersection would
give a shared grid point. Put
\(f_{n,J}=\sum_B z_{n,J,B}{\bf1}_{B^*}\).
A product of first differences \(\Delta_E\)
with steps \(r_j>0\) in the coordinate set
\(E\) satisfies, in dimension \(h\),
\[
     \sum_{n,J}\|\Delta_E f_{n,J}\|_2^2
                   \ll L^{h-|E|}\prod_{j\in E}r_j .
\]
At a point at most \(2^{|E|}\) boxes contribute
by disjointness on each translate. Use Cauchy
and the symmetric difference bound \(2r_j\)
for each changed interval. In Fourier variables
split each coordinate into \(|u_j|\le1\) and
dyads \(H_j\le|u_j|\le2H_j\) above one.
On each product cell take \(r_j=1/H_j\) for
the high coordinates, using angular frequencies.
Their difference multipliers are bounded away
from zero. Plancherel and Cauchy give on the cell
\[
      \int\left(\sum_{n,J}|\widehat f_{n,J}(u)|^2
                   \right)^{1/2}du\ll L^{(h-|E|)/2}.
\]
Convolve with smooth unit-mass bumps of radius
\(N^{-C-2}\) in each coordinate. List point
values are unchanged and rapid decay beyond the
reciprocal radius makes summation of the cell
bounds cost at most powers of \(L\).
Fourier inversion and Cauchy in \(n,J\), using
the common-twist bound, give the claimed norm
by duality. No factor in the size of the
families occurs.

Finally round the integer counts back to real
lengths. The absolute error in each box is
\(\lesssim1\) by the bound on the sum of (1).
Its absolute sum at each target is
\(\lesssim N\): for each fixed record pair
the selected physical intervals are disjoint,
so both their lengths and integer counts sum
to \(O(N)\). This costs \(\lesssim N^2\) in
total square. To remove proper prime powers
from either variable, use the same disjointness.
Their total mass at a target on the first side
is \(\lesssim\sum_{a\le(4N)^{1/3}}\sqrt{N/a}
 \lesssim N^{2/3}\), and each opposite integer
has only subpower multiplicity. Reversing sides
is identical. The total squared cost is
\(\lesssim N^{7/3}\). This finishes Theorem 1.

## 10. Inputs and distinctions

* [D] External primitive Dirichlet critical-line
  theorem, including conductor one, OpenAI family 384,
  commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  We use this input through [S], [C], [P] and
  directly for the character estimates in
  Sections 5 and 7. We did not rebuild it.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang,
  *A mean-square estimate for the binary Goldbach
  problem under Dirichlet GRH*, Hexagon
  2612.01454v1, Theorem 1.1 and Sections 2–6.
  We use the equation numbers of that version.
  Project commit
  af617a84fae60f3c40e6e54e99ffe2a9232678f4
  adds Z. Wang as fourth author. The ordinary
  \(19/8\) bound, bilinear lattice estimate,
  prime extraction and graph and path bounds
  originate there. The convolution identity used
  in Section 3 is D. R. Heath-Brown's generalized
  Vaughan identity (Canadian Journal of Mathematics,
  1982).
* [S] Note 64r1, *A scale-weighted mean square for
  the signed B22 integrals*, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f,
  Sections 2, 3 and 6. Its fourth-moment bound
  \(N^{5/2}A^{-1/2}\) up to logarithms already
  suffices for (7) when \(A\ge N^{1/4}\), and
  saves a power for \(A\ge N^{1/4+\eta}\).
  It also records the simultaneous box method
  from Note 37.
* [C] Note 79r1, *A prime corner for the full B22
  mean square*, SHA-256
  234461a56e7ced1b3f96fc99f374d3bcbd1b7285401b39a6c0e2aa91e36d2d7b,
  especially Sections 3–7, including the
  consecutive prime dilations. [P] Note 80,
  *A positive semiprime comparison for the
  ordinary Goldbach error*, SHA-256
  35af037ecb7d2c2c6b8bc97d8c1dd0bfedc9198b8ebe3b27f11964512719b7ab,
  especially Sections 4–7. Here the short label
  can be an arbitrary integer with arbitrary
  bounded coefficient; (12)–(14) handle a prime
  obtained outside that group. In Sections 5–7
  the second dilation need not be prime, and
  (22) concerns the whole interval of units as
  a majorant, not a character sum estimate with
  arbitrary coefficients.
* A. D. Droll, Hexagon 2611.01394v1,
  Sections 2.2 and 3, uses a Ramanujan center
  and its self-convolution at formal label one.
  The quadratic comparison in Sections 8–9
  builds on the dyadic projection and model
  products of the earlier working Notes 35–36;
  it is proved here with both labels, signs
  and a finite endpoint. The factors in (1)
  already occur in Note 69 and [P].

These are analytic paper arguments. The
uniformity in (3) does not permit choosing
unrelated coefficient lists at every target,
nor does it give a pointwise estimate. It does
not lower the ordinary whole-range upper
exponent of [Z] or settle the B22 signed
problem.

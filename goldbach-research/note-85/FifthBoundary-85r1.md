# Excluding the fifth-root boundary in the binary Goldbach mean square

**Research note 85r1.** 16 December 2026 UTC. AI-assisted paper draft.

The research archive of Zhou and collaborators
already presents exclusions [31], [34] of
the five-factor endpoint in the whole-range
\(19/8\) method [Z]. We give an alternative
proof and applications. We count denominators
simultaneously over many exchange graphs,
as in the different regime of [31a]. A positive
Fourier kernel then forces a second dilation, at the
fourth root rather than the fifth root. Its
labels are integers and may share factors.
We keep the extra residue in the lift, and
obtain a strict loss. This shrinks the
critical support for arbitrary short weights
and leaves just one prime band in a positive
semiprime comparison. It uses the external
Dirichlet theorem [D]. The four-factor case
remains; we do not improve the ordinary
whole-range exponent here.

## 1. Results

Use \(e(x)=\exp(2\pi ix)\), normalized circle
measure and distance \(\|\cdot\|\) to the
integers. Let \(N\) be a large integer,
\(Q=\sqrt N\),
\[
 \lambda_Y(x)=\min_{q\ge1}(q+Y\|qx\|),\qquad
 \mathfrak d=\{x: \lambda_N(x)\ge N^{1/3}/10\}.
\]
Use half-open dyads of factor two.
For \(1\le A\le(4N)^{1/3}\), \(AP\le4N\),
intervals \(I,K\) with \(K\subset[1,4N]\),
and complex \(|u_a|\le1\), put
\[
 F(x)=
   \sum_{\substack{a\sim A,\ k\sim P\\ k\in I,\ ak\in K}}
                     u_a\Lambda(k)e(akx).                       \tag{1}
\]
Here \(\Lambda\) is the von Mangoldt function.

**Theorem 1.** With [D], for every fixed
\(\eta>0\) there is a \(\delta(\eta)>0\)
such that
\[
          \int_{\mathfrak d}|F|^4\ll_\eta N^{19/8-\delta(\eta)}
                                                                  \tag{2}
\]
if the supported labels are outside
\[
              [1,N^\eta]\ \cup\
                   [N^{1/4-\eta},N^{1/4+\eta}].                 \tag{3}
\]
One may also take prime-only logarithmic
weights on \(k\).

In particular, the fifth-root neighborhood
in [W], Theorems 1 and 2, can be deleted from
the list of possible critical bands. For
clarity we state the physical consequence.
Put
\[
 \mathfrak S(v)=\prod_{p\mid v}\frac p{p-1}
                 \prod_{p\nmid v}\left(1-\frac1{(p-1)^2}\right),
\quad
 J_{a,b}(n)=
 \begin{cases}
  g\mathfrak S(abn/g^3)/(ab)&(a,n)=(b,n)=(a,b)=g,\\
  0&\text{otherwise},
 \end{cases}
\]
with products over primes and parentheses
denoting gcd. For \(s=\pm1\), use
\[
 D_{a,b}(n,I)=
 \sum_{\substack{ak+s b\ell=n\\ak\in I,\ b\ell\in[1,4N]}}
       \Lambda(k)\Lambda(\ell)-|I|J_{a,b}(n).
\]
Each weight may instead be logarithmic on
primes only. Here \(I\) is a real interval of
length \(|I|\), with arbitrary endpoints,
inside \(\{x\in[1,4N]:s(n-x)\in[1,4N]\}\).

**Corollary 2.** With [D], if one of the two
lists \(|u_a|,|v_b|\le1\) on positive labels
at most \((4N)^{1/3}\) is supported outside (3),
then for some \(\delta>0\)
\[
 \sum_{N\le n\le2N}\sup_{\mathcal I_n}
    \sum_{I\in\mathcal I_n}
       \left|\sum_{a,b}u_a v_b D_{a,b}(n,I)\right|^2
                 \ll_\eta N^{19/8-\delta}.                     \tag{4}
\]
Use finite families of disjoint intervals and
lists fixed across the targets. This includes
the simultaneous active-record and disjoint
box version [W], (5), with precisely its
spacing, complexity and per-label absolute
mass conditions. The sign, weight types and
families can be maximized separately at
each target.

Here is a further application with no
arbitrary weights. Fix \(0<\kappa\le1/100\),
and put
\[
 \mathcal A_0=\{1\},\quad
 \mathcal A_1=\{a\text{ prime}:
             N^{1/4-\kappa}\le a\le N^{1/4+\kappa}\}.
\]
Take \(c_1=1,\ c_a=3/4\) on \(\mathcal A_1\)
and let \(w_a(x)=\log x/\log(x/a)\)
for \(x\ge2a\), zero otherwise. Write
\[
\begin{split}
 D_{ij}^*(n)&=\sum_{a\in\mathcal A_i,\ b\in\mathcal A_j}c_a c_b
 \left\{\sum_{ap+b\ell=n}^{p,\ell\ {\rm prime}}
        \log(ap)\log(b\ell)
 -J_{a,b}(n)\int_0^n w_a(x)w_b(n-x)\,dx\right\},\\
 \mathcal E(n)&=\sum_{k=1}^{n-1}
              \Lambda(k)\Lambda(n-k)-n\mathfrak S(n).
\end{split}
\]
The counts are ordered, allowing equal labels.

**Corollary 3.** With [D], for some
\(\delta(\kappa)>0\)
\[
 \sum_{N<n\le2N}
   \big(|\mathcal E-D_{11}^*|^2+|\mathcal E+D_{01}^*|^2\big)(n)
                         \ll_\kappa N^{19/8-\delta(\kappa)}.      \tag{5}
\]
The same holds with \(D_{00}^*\) in place of
\(\mathcal E\). Thus a fixed power improvement
over \(19/8\) for any one of these four
individual squared sums implies one for each
of the others. This works on all targets or
on even targets. The two-band form is [P],
Theorem. Neither the size of the error in (5)
nor the equivalence bounds an individual sum
by a smaller power.

## 2. From the five groups to an incidence problem

Work on a sequence tending to infinity, taking
subsequences throughout. Exponents are to
base \(Q\): a quantity with exponent \(a\)
is \(Q^{a+o(1)}\). Write \(\lesssim\) for an
upper estimate up to \(Q^{o(1)}\), and
\(\gtrsim\) similarly. Decimal exponents in
the proof are exact. We retain exponents at
selections among logarithmically or subpower
many classes. Upper bounds refer to limiting
exponents, not bounds with constant factors
at the endpoint.

Suppose no fixed saving holds in (2).
A separated level as in [W], (8), exists:
there are \(R\) observations \(x\in\mathfrak d\)
separated by \(1/N\) with
\[
 H\le |F(x)|<2H,\qquad RH^4/N\gtrsim Q^{19/4}.
\]
Indeed use a maximal separated sample at
one dyadic level. We first work with
\(\Lambda\). By [W], Theorem 2, the exponent
of \(A\) must be \(2/5\), since the two
other possibilities \(0,1/2\) are forbidden
by the fixed gaps in (3). Sections 3–4 of
[W] give the five equal groups in the retained
Heath-Brown expansion: in a four-group
configuration no atom has size exponent
\(2/5\). In the remaining five-group case
the exponents are
\[
  R:1.15,\qquad H:1.4,\qquad AP:2,\qquad
           m=.4,\quad g=.8,\quad u=.05,\quad \nu=1.2.
\]
Our proof rules out this five-group endpoint
itself, even without the condition on \(A\),
whenever reached by the argument of [W].
This is the closed-boundary configuration
in [Z], Section 1.1. The exclusion itself
is not a priority claim: see [31], [34]
and the comparison after (23).

We specify what we need from the extraction.
Take the retained Farey dyad of [W], Section 2,
with denominator exponent \(r_0\in[.95,1]\).
Write \(X\) for its observations. Then
\[
 \begin{split}
 &\lambda_N(X)\gtrsim Q^{r_0},\\
 &\#\{X:\|qX\|\lesssim W/N\}\lesssim W Q^{-.8}
        \quad(1\le q\lesssim W,\ 1\lesssim W\lesssim N).
 \end{split}                                                      \tag{6}
\]
By [W], Section 4, a group not containing the
arbitrary atom gives the prime dilation.
More explicitly, in the ordered factorization
the first prime crossing the prefix threshold
\(Q^{1/7}\) must have exponent .4 by the
subset test; the prime is in a dyad \(M\)
and the complementary polynomial has bandwidth
\(O(N/M)\) and subpower-bounded coefficients.
Use the large values at the dilated observations
as in [Z], Section 4.2. The details and
bounds with \(r_0\) retained are in [F],
Section 5, (11)–(12), with no folding.
All the prime-sampling inequalities there
are strict at the present values:
\(2m<r_0,\ 2(r_0-m)<2-m<2r_0,\ m-2v-2u=.1\)
with \(v=.1\).

Consequently for some \(0\le\tau\le r_0-.95\)
there is an incidence set of pairs \((X,s)\),
with \(s\sim M\) prime, satisfying
\[
 \begin{split}
  &\#\{(X,s)\}=Q^{1.55-\tau+o(1)},\\
  &\#\{y_s(X)\}\lesssim Q^{1.2-2\tau},\qquad
   \#\{X:(X,s)\text{ present},\ y_s(X)=y\}
                                  \lesssim Q^\tau .
 \end{split}                                                      \tag{7}
\]
Here \(y_s(X)\) is the center of the cell
containing \(sX\) on a regular half-open grid
of \(\lceil N/M\rceil\) cells. The last bound
follows by truncation from the squared
multiplicity estimate [F], (16).
To recall the argument, for any label dyad
\(P_1\) of exponent \(b=.4\) or .5 and any
such incidences at resolution \(P_1/N\), if
\(n_{y,j}\) is the multiplicity of center
\(y\) with label \(j\), then
\[
                 \sum_{y,j}n_{y,j}^2\lesssim P_1 R.              \tag{8}
\]
One may use **all integer labels**. Majorize
the close pairs by a normalized Fejér kernel
of length a small constant times \(N/P_1\).
The zero term is \(\ll P_1^2R^2/N\).
The nonzero frequencies \(kj\ll N\) in
absolute value have subpower multiplicity
by the divisor bound, so the dual additive
large sieve gives the claim. Remove
multiplicities above twice this squared bound
divided by the incidence count, adjusting
constants to retain a fixed fraction.

Finally remove observations of degree below
one half of the retained count divided by
\(R\); keep all incidences at the others.
Thus (7) holds with degree at least
\(Q^{.4-\tau-o(1)}\) everywhere on the
remaining set \(\mathcal X\). We only use
\(|\mathcal X|\lesssim Q^{1.15}\), not a
matching lower bound. No subsequent selection
in individual graphs changes this original
list of available incidences.

We shall derive a contradiction from
(6)–(7) and this degree bound. The main
steps are a graph count with two uses, the
necessity of many rich denominator rows in
the first use, and an inverse Fourier step
supplying the second use.

## 3. Two exchange graphs

Keep the moving prime labels \(s\) of (7).
For the fixed labels use a dyad of integers
\(j\sim P_1\) of exponent \(b\), with
incidences on \(\mathcal X\) at resolution
\(P_1/N\) and centers \(y_j(X)\) as in (7).
The two cases are
\[
 \begin{array}{c|c|c|l}
  &b&\tau&\text{fixed incidences}\\ \hline
   {\rm I}&.4&0\le\tau\le.05&\text{use (7) again},\ \sigma=\tau\\
   {\rm II}&.5&.05&\text{use (9) below},\ 0\le\sigma\le.45 .
 \end{array}
\]
The required bounds in both cases are
\[
 \begin{split}
   i&=1.15+b-\sigma,\qquad
       \#\{(X,j)\}=Q^{i+o(1)},\\
   \#\{y_j(X)\}&\lesssim Q^{1.2-2\sigma},\qquad
                                  n_{y,j}\lesssim Q^\sigma .
 \end{split}                                                      \tag{9}
\]
Case II will be forced in Section 6. It
differs from the mixed case in [A] in that
neither primality nor the small upper bound
.05 for \(\sigma\) is assumed for the fixed
labels.

Use the exchange count of [Z], Section 5,
and [A], Section 7. Select dyadic degrees
first at the fixed labels, then at their
centers, keeping the exponent \(i\).
The numbers of labels after the first
selection and centers after the second
have exponents
\[
                  b-\pi,\qquad n=1.2-2\sigma-f,
                      \qquad \pi,f\ge0.
\]
The corresponding degrees have upper
exponents \(i-b+\pi,\ i-n\). The moving
incidences remain unchanged.
Let \(v_{jj'}\) count ordered pairs of
observations with the two indicated fixed
labels reaching a common fixed center,
setting \(v_{jj}=0\). Thus
\[
 \begin{split}
   \sum_{j,j'}v_{jj'}&\lesssim Q^{m_0+2b},\qquad
   \sum_{j'}v_{jj'}\lesssim Q^{m_0+b+\pi},\\
   m_0&=2i-n-2b=1.1+f .
 \end{split}                                                      \tag{10}
\]

Count walks \((s,X,j)\) with the indicated
incidences, excluding \(s\mid j\). Only
\(O(1)\) moving primes per fixed label
are excluded. The walk count and the count
of ordered pairs of walks sharing \(s\) and
the fixed center have lower exponents
\[
       l_1=i+.4-\tau,\qquad
       l_2=2l_1-(.4+n)=1.5+2b-2\tau+f .
\]
Use the moving degree, then Cauchy.
At one walk, partners with \((j,j')\ge B\)
number at most \(\lesssim P_1 Q^\sigma/B\)
for \(1\le B\le 2P_1\), by the divisor
bound and (9). In particular the diagonal
\(j=j'\) is negligible:
\(l_2-l_1=b-.05-\tau+\sigma+f\)
exceeds \(\sigma\) by a fixed power.
If the actual walk exponent is \(l_1+a\),
\(a\ge0\), use \(l_2+2a\) for the pair
exponent, which only strengthens these
comparisons.

Retain a dyad for \(r=(j,j')\) of exponent
\(\beta\), and one for the positive \(v_{jj'}\)
of exponent \(m'\), preserving the lower bound.
We have
\[
 \beta=0\text{ in I},\qquad
        0\le\beta\le .1-f\text{ in II},                         \tag{11}
\]
the latter by the partner bound. Define
\[
 \xi=(m'-m_0-2\pi)_+,\quad m_G=m_0+2\pi+\xi,\quad
                 b_*=\max(\beta,\pi+\xi).
\]
The symmetric list of selected fixed label
pairs has degree at most \(Q^{b-b_*+o(1)}\):
use the gcd condition, the label count and
(10). Also \(v_{jj'}\lesssim Q^{m_G}\).

Call a pair of walks a record and retain as
data apart from \(s\) the tuple
\((y_s(X),y_s(X'),j,j')=(y,y',j,j')\).
At prescribed data and \(s\) there are
\(\lesssim Q^\tau\) records: (7) controls
the first observation and its fixed center
then gives a second cell for the second
observation. Two cells with labels \(s,j'\)
prescribe \(O(1)\) points, since
\((s,j')=1,\ MP_1/N=o(1)\). Indeed for
two choices the nearest integers for their
dilated difference cross-multiply exactly,
so the difference is \(O(1/N)\) modulo one.
Here and below all observations are separated
by \(1/N\).

We have \(\|jy-j'y'\|\ll P_1 M/N\).
The number of possible data tuples has
upper exponent
\[
             e_* = 1.2-2\tau+2b-b_* .                           \tag{12}
\]
Indeed use a normalized Fejér majorant of
length a small constant times \(N/(P_1M)\),
of exponent \(1.6-b\ge1.2-2\tau\) in either
case. Its zero term costs at most the number
of fixed pairs times the square of the moving
center count divided by this length.
For the nonzero terms use \(2|ab|\le |a|^2+|b|^2\)
across the pairs, then the fixed pair degree
and the dual additive large sieve at moving
centers. The frequencies \(kj\ll N/M\)
have subpower multiplicity. This proves (12)
as in [Z], (5.4).

Pair records with the same data. We may
require distinct moving labels \(s,s'\),
since \(l_2-e_*=.3+f+b_*>\tau\).
For each fixed \(j,j'\), use the \(v_{jj'}\)
ordered pairs as vertices. A pair of records
gives a directed edge between two vertices
with labels \(s,s'\): in each coordinate the
two moving labels give the same moving center.
Reversal swaps the two labels. The vertices
and labels recover the records, and both
moving labels are coprime to \(jj'\).
The total directed edge count has lower
exponent \(2l_2-e_*\). By (10) choose a graph
of at least the resulting average degree and
prune vertices below a quarter of this
degree. Its order is \(\lesssim Q^{m_G}\)
and minimum outdegree \(\gtrsim Q^{.8-H_G}\),
where
\[
 \begin{split}
  H_G&=.1+2\tau-f-b_*,
       \qquad z_*=m_G+2H_G\\
     &=1.3+4\tau-f+2\pi+\xi-2b_*\le1.5 .
 \end{split}                                                      \tag{13}
\]
In fact \(.8-H_G=2l_2-e_*-(m_0+2b)\).
Prescribing either moving label at one
vertex leaves \(\lesssim Q^{.4+\tau}\)
edges, strictly smaller in exponent. Choose
the other moving label, apply (7) in one
coordinate, and use the fixed and moving
cells in the other.

## 4. A lift with a residue coordinate

Use one of the graphs of Section 3.
Write \(j=r a_1,\ j'=r a_2\),
\((a_1,a_2)=1\), and set
\[
 \mathcal A=NP_1/r,\qquad A_*=2+b-\beta,\qquad
       g'=.8-\beta .
\]
Choose integers \(k_1,k_2\) with
\(a_1 k_1-a_2 k_2=1,\ (k_1,r)=1\).
One may translate \(k_1\) by multiples
of \(a_2\), avoiding zero at each prime of
\(r\) not dividing \(a_2\), by the Chinese
remainder theorem. For a vertex
\(x=(X_1,X_2)\), take the nearest integer
to \(j X_1-j'X_2\) modulo \(r\), denoted by
\(h_x\). There is a point \(\alpha_x\) on
the circle with
\[
 \begin{split}
 X_1&=a_2\alpha_x+k_1 h_x/r+O(1/N),\\
 X_2&=a_1\alpha_x+k_2 h_x/r+O(1/N)\pmod 1 .
 \end{split}                                                      \tag{14}
\]
Indeed nudge one observation by \(O(1/N)\)
to satisfy the nearest integer relation
exactly, subtract the two residue terms and
use that the kernel of
\((u,v)\mapsto a_1u-a_2v\) on the two-torus
consists precisely of \((a_2 t,a_1 t)\).
Choose one lift at each vertex.
With \(h_x\) fixed, every interval of length
\(O(1/\mathcal A)\) contains \(O(1)\) lifts
counted with multiplicity, by projection.
For an edge \(x\to z\) with labels \(s,s'\),
\[
  sh_x\equiv s'h_z\bmod r,\qquad
  s\alpha_x-s'\alpha_z=j_{xz}+O(M/\mathcal A),\quad
                                    j_{xz}\in\mathbb Z.          \tag{15}
\]
For the congruence, multiply the two moving
cell relations by \(j,j'\) and subtract.
The error \(O(P_1M/N)\) tends to zero and
both coefficients are multiples of \(r\).
Thus the two residue contributions in (14)
cancel modulo one. Both coprime multiples
\(a_1,a_2\) of the lift difference in
(15) lie within \(O(M/N)\) of integers,
so cross-multiplication gives (15).
All moving primes are units modulo \(r\).

Here are the two row bounds, valid for
\(1\lesssim W\lesssim Q^{1.5}\):
\[
 \begin{split}
  &\#\{x:\|q\alpha_x\|\lesssim W/\mathcal A\}
              \lesssim WQ^{-g'}\qquad(1\le q\lesssim W),\\
  &\#\{q:1\le q\lesssim W,\
         \|q\alpha_x\|\lesssim W/\mathcal A\}
      \lesssim W^2/\mathcal A+W Q^{\beta-r_0}
      \lesssim Q^{.6}.
 \end{split}                                                      \tag{16}
\]
In II we will have \(r_0=1\), as follows
first from case I. For the second bound, (14)
and (6) at \(qr\) give
\(\lambda_{\mathcal A}(\alpha_x)\gtrsim
Q^{r_0-\beta}\). Use volume in rank two,
height in rank one. In I use
\(A_*=2.4,\ r_0\ge.95\); in II use
\(A_*=2.5-\beta,\ \beta\le.1\).

For the first line, write the approximating
numerator as \(u\bmod q\), not necessarily
a unit. Then \(X_1\) lies within
\(\lesssim W/(qN)\) of
\[
  a_2u/q+k_1 h_x/r,\qquad
         D_q=\operatorname{lcm}\big(q/(q,a_2),r\big).
\]
These possible rationals form the subgroup of
order \(D_q\), each with multiplicity \(qr/D_q\)
on the complete pairs of residues. Since
\(WD_q/(qN)\le Wr/N=o(1)\), each \(X_1\)
admits at most one rational. Equation (6)
with denominator \(D_q\) and budget \(WD_q/q\)
allows at most
\(\lesssim (WD_q/q)Q^{-.8}\) observations.
This budget dominates \(D_q\) up to subpowers.
For fixed \(X_1,u,h_x\), the lift is within
\(\lesssim W/(q\mathcal A)\) of \(u/q\),
so its multiple by \(a_2\) varies by \(o(1)\)
there. The first line of (14) therefore
restricts the lift to an arc of length
\(O(1/\mathcal A)\), giving \(O(1)\) choices.
Multiplying by \(qr/D_q\) proves (16).
In particular the residue loss is \(r\),
not its square.

### Paths and rotations

Use \(V_G,E_G\) for the vertex and directed
edge counts after pruning. The following is
the path argument of [Z], Section 6, in
the form of [F], (24)–(26). We give the
checks for (14)–(16), including the possible
equality. We may use any \(H_G\le.2\)
and order exponent bound \(m_G\) giving
minimum degree \(\gtrsim Q^{.8-H_G}\) and
\(z_*=m_G+2H_G\le1.5\).
Count paths \(x\to z\to y\) with distinct
moving primes \(s,s',\ell,\ell'\); the
prescribed-label bound after (13) retains a
fixed fraction of the necessary continuations.
Select a dyad \([D,2D)\) of path counts per
ordered endpoint pair, retaining \(P_0\) paths.
Then
\[
 V_G Q^{1.6-2H_G}\lesssim E_G Q^{.8-H_G}
   \lesssim P_0\le2D V_G^2,\qquad Z=M^4/D\lesssim Q^{z_*}.
                                                                  \tag{17}
\]
Thus \(D\gtrsim Q^{.1}\). For each path,
\[
 U_1\alpha_x-U_2\alpha_y-J=O(M^2/\mathcal A),\qquad
 U_1=s\ell,\ U_2=s'\ell',\quad J=\ell j_{xz}+s'j_{zy}.
\]
At given endpoints each coprime product pair
comes from \(O(1)\) paths: fix the ordering,
and the middle residue is determined by
(15) since \(s'\) is a unit modulo \(r\).
The two coprime multiples by \(s',\ell\) of
a difference of middle lifts are within
\(O(M/\mathcal A)\) of integers, giving
\(O(1/\mathcal A)\) spacing tolerance on
the lifts. Use (14). This argument also
works when a prime repeats inside a product.

The triples \((U_1,U_2,J)\) at selected
endpoints have rank at least two by the
product bound and coprimality. Rank three
would give \(D\ll M^6/\mathcal A\) by
volume, impossible since \(ZM^2/\mathcal A=o(1)\).
The primitive plane normal gives integers
\[
 \begin{split}
   &1\le q\ll Z,\quad(q,u_x,u_y)=1,\quad
                  |q\alpha_i-u_i|\ll Z/\mathcal A\quad(i=x,y),\\
   &U_1u_x-U_2u_y=qJ
                 \quad\text{for all paths of the endpoints}.
 \end{split}                                                      \tag{18}
\]
Indeed project the saturated plane lattice
in the preceding box to each pair of
coordinates, bounding each nonzero projection
determinant by the corresponding area divided
by \(D\) up to a constant, as in [F], (25).
Choose one normal per endpoint pair.

Discard pairs with a nonunit numerator: any
prime dividing \((q,u_y)\) divides \(U_1\).
For a given \(x\) there are \(\lesssim Q^{.6}\)
possible \(q\) by (16), with \(O(1)\) such
prime factors per \(q\). Dividing at \(y\)
by that prime, (16) allows
\(\lesssim(Z/M)Q^{-g'}\) choices of \(y\).
Write \(\Delta_i=\mathcal A(q\alpha_i-u_i)\),
\(W_i=q+|\Delta_i|\). Among unit approximants
discard also \(W_x\le\sqrt{\mathcal A}\):
there are \(O(1)\) such primitive choices per
\(x\) by volume or uniqueness on a line,
with \(\lesssim ZQ^{-g'}\) choices of \(y\).
Use these exclusions in both orders.
The relative loss exponents after multiplying
by \(2D\) and comparing to (17) are at most
\[
            2H_G+.6-g'-.4<0,\qquad 2H_G-g'<0 ,
\]
since \(g'\ge.7\).

All path labels are now units modulo \(q\),
by (18). At the middle vertex the integer
\[
 u_z=(s u_x-qj_{xz})/s'=(\ell'u_y+qj_{zy})/\ell
\]
is well defined by \((s',\ell)=1\) and is a
unit modulo \(q\). Relation (15) implies
\(s\Delta_x-s'\Delta_z=O(Mq)\) and the
analogous second relation. Hence
\(W_x\asymp W_z\asymp W_y\).
Select a dyad \(W\) for \(W_x\) and a dyad
\(Q_0\) for \(q\) retaining the path exponent,
so \(\sqrt{\mathcal A}\ll W\ll Z,\ Q_0\ll W\).
For \(q\sim Q_0\) let \(n_q,E_q,P_q\) count
the vertices in this row (unit numerators at
comparable budget), the directed edges with
unit labels and the exact numerator identity,
and the paths assigned to the row by (18).
Use sufficiently wide fixed comparison constants.
The numerator is unique since \(Z/\mathcal A=o(1)\).

We have
\[
 \begin{split}
   &n_q\lesssim W Q^{-g'},\qquad
         \sum_{q\sim Q_0}E_q\ll E_G(1+Q_0W/(M\mathcal A)),\\
   &P_q\ll E_q\sqrt{n_q}\,M^4/(W\sqrt D).
 \end{split}                                                      \tag{19}
\]
For the second bound the lattice of
\((q,\Delta_x)\) for one edge has covolume
\(s'\mathcal A\), by
\(s u_x\equiv qj_{xz}\bmod s'\).
Use volume in a box of radii \(O(Q_0),O(W)\)
or primitivity on a line.

For the last bound, the rotation proof in
[Z], Lemma 6.1, and [F], Section 8, works
without further residue losses. Between
two row endpoints there are \(O(L_*)\)
paths with coprime products, \(L_*=M^4/W\).
Indeed compare their product pairs to one
such pair. Their determinant is a multiple
of \(q\) by the row identities and is
\(O(M^4q/W)\), by eliminating a displacement
comparable to \(W\) when \(q\) is smaller
than a sufficiently small multiple of \(W\),
and trivially otherwise. Coprimality and
comparable product sizes give \(O(1)\) choices
per determinant. The lift argument above
controls middle vertices. Sharing a prime
between first products or between second
products costs \(O(1+L_*/M)=o(D)\), since
the determinant is divisible also by that
prime, and \(z_*-A_*/2-.4<0\).

For the count \(P(z)\) of assigned paths
through any given middle vertex, pair each
with another path of the same endpoints
avoiding these shared primes. All paths of
the selected endpoints have the same
assignment, so there are \(\gg D P(z)\)
pairs. Rotate to two paths from \(z\) to
the other middle vertex, one via each
endpoint, with coprime products by the
exclusions. The rotated paths recover the
originals and use the same row, giving
\(D P(z)\ll n_q L_*^2\).
Take the geometric mean with the squared
outdegree bound and sum over \(z\). This
proves (19).

## 5. Many graphs force many denominator rows

Combine (17) and (19) to obtain
\[
  1\lesssim Q^{H_G-g'/2}\sqrt{Z/W}
                     \left(1+\frac{Q_0W}{M\mathcal A}\right).   \tag{20}
\]
The two upper exponents here are
\[
  H_G-g'/2+(z_*-A_*/2)/2,\qquad
  H_G-g'/2+2z_*-.4-A_* .                                        \tag{21}
\]
In case II, \(H_G\le.2-\beta\) by (13),
\(A_*=2.5-\beta,\ g'=.8-\beta,\ z_*\le1.5\).
Thus the exponents are at most
\(-.075-.25\beta\) and \(-.1+.5\beta\),
both strictly negative by (11).
**Case II is impossible** when \(r_0=1\).

In I, \(A_*=2.4,\ g'=.8\); the first exponent
is at most \(-.05\) and the second at most
zero. Hence in (13) we must have
\[
 H_G=.2,\quad z_*=1.5,\quad
       \tau=.05,\quad r_0=1,\quad f=\pi=\xi=0 .                  \tag{22}
\]
Here \(r_0=1\) follows from \(\tau\le r_0-.95\).
Thus the order of any graph in the selected
dyads is at most \(\lesssim Q^{1.1}\).
For the original incidences (7) every
observation has moving degree at least
\(Q^{.35-o(1)}\), with multiplicity per
prime and center \(\lesssim Q^{.05}\),
and there are at most \(\lesssim Q^{1.1}\)
moving centers.

### Keeping the whole graph family

We use more than the existence of one graph.
In the selections of Section 3 in case I,
there are at least \(Q^{2.5-o(1)}\) directed
edges in total, since \(l_2=2.2,\ e_*=1.9\).
Select a dyad of edge counts per fixed ordered
pair \(p_1,p_2\) (the primes \(j,j'\)) retaining
that exponent as a lower bound. There are
at most \(\lesssim Q^{.8}\) pairs, so every
selected graph has at least
\(Q^{1.7-o(1)}\) edges. No such edge dyad can
have exponent greater than 1.7. Otherwise
pruning a single graph at a quarter of its
average degree gives \(H_G<.2\) in (20),
a contradiction. Hence there are
\(Q^{.8+o(1)}\) fixed pairs. Prune each graph
at a quarter of its average degree, retaining
a fixed fraction of its edges and minimum
degree \(\gtrsim Q^{.6}\).

In each of these graphs repeat the path
count. By (17) the surviving path count
has lower exponent 2.3.
One may also select a dyad for \(n_q\) in
the last step, retaining the path exponent,
and use (19) on this subset of rows. Equality
of exponents in the second term of (20)
then forces
\[
    Z,\ W,\ Q_0:1.5,\qquad D:.1,\qquad n_q:.7 .                  \tag{23}
\]
Indeed before the replacements in (20) the
term has size, up to subpowers,
\[
             Q^{.2}\sqrt{Z n_q}\,\frac{Q_0}{M\mathcal A}.
\]
Each of \(Z\), the individual denominator
scale \(Q_0\), and \(n_q\) must attain its
upper exponent. Also \(Q_0\ll W\ll Z\).
Since \(P_q\le2D n_q^2\) by assignment to
ordered endpoints, we need at least
\(Q^{.8-o(1)}\) distinct denominators per
graph. These conclusions can be used
uniformly: select dyads retaining at least
the inverse logarithmic losses at each
step; a sequence of exceptions to any
limiting exponent with a fixed gap would
itself contradict (20)–(23).

### Earlier single-graph alternative

Already at (23) the argument of [34],
Sections 2–3, can close this case. It does
not require the prime sum that produced the
graph. Indeed fix **one** surviving graph
and let the exponent of the number of rich
denominators be \(l\ge.8\). The lift spacing
at \(1/\mathcal A\), order bound \(Q^{1.1+o(1)}\),
unit numerators and (23) are exactly the
needed inputs. For some row the sum of its
intersection sizes with the other rows is
\(\gtrsim Q^{l+.3}\) by Cauchy on vertices.
The short-determinant character estimate of
[34], (5)–(9), bounds this by
\(\lesssim Q^{l-.2}+Q^{l/2+.65}\), a
contradiction. In particular that earlier
archive argument also suffices for the
post-extraction step with the arbitrary short
weight here. The following separate proof
instead uses the whole family, recovering
a new dilation on the original observations.

### Projecting and counting over the fixed pairs

The all-pair projection and full-interval
character bound below also occur in [31a],
Section 8, at a different quantitative
boundary. We apply them to the present
exponents and feed the denominator set
back to integer dilations in Section 6.

A denominator in (23) is coprime to
\(p_1p_2\). For example if \(p_2\mid q\),
(14) with \(r=1\) implies
\[
       \|(q/p_2)X_1\|\lesssim W/(p_2N).
\]
By (6) this gives at most \(\lesssim Q^{.3}\)
first coordinates. Each determines the fixed
center and there are at most
\(\lesssim Q^{.05}\) second coordinates by
(7). This contradicts (23); reverse roles for
\(p_1\).

Choose one common \(C=Q^{1.5+o(1)}\)
dominating all the selected denominators and
the projected error budgets below. For each
denominator define
\[
  \mathcal H_q=\{X\in\mathcal X:\ \|qX\|\le C/N,\
                     (a_X,q)=1\},\qquad
       a_X=\text{nearest integer to }qX\bmod q .
\]
In the notation for \(a_X\), take the nearest
integer first, then reduce modulo \(q\).
Equation (6) gives
\(|\mathcal H_q|\lesssim Q^{.7}\).
For each row vertex, (14), (16) and the
unit numerator \(u_x\) give
\[
   a_{X_1}\equiv p_2u_x,\qquad
   a_{X_2}\equiv p_1u_x\bmod q,\qquad X_1,X_2\in\mathcal H_q .
\]
Indeed projection costs \(O((W+q)/N)\) in
the distance of \(qX_i\) to that integer.
Each residue occurs at most \(Q^{o(1)}\)
times, since the corresponding arc has
length \(O(C/(qN))\) and \(q=Q^{1.5+o(1)}\).
So \(X_1\) determines \(X_2\) up to a
subpower in a given graph. In particular
\[
                         |\mathcal H_q|=Q^{.7+o(1)} .           \tag{24}
\]

For a fixed \(q\), count vertices over all
the fixed pairs at once. They give solutions
to \(p_1a_{X_1}\equiv p_2a_{X_2}\bmod q\).
Enlarge the two prime lists to **all**
integers \(j\sim M\) coprime to \(q\),
and use multiplicative orthogonality.
Writing \(H_q=|\mathcal H_q|\), the count
is at most
\[
 \begin{split}
 \frac1{\varphi(q)}\sum_{\chi\bmod q}
       \left|\sum_{j\sim M}\chi(j)\right|^2
       \left|\sum_{X\in\mathcal H_q}\chi(a_X)\right|^2
       &\lesssim M^2 H_q^2/q+M H_q\\
       &\lesssim Q^{1.1}.
 \end{split}                                                      \tag{25}
\]
For the principal character use the trivial
bound. For every other character the flat
interval bound \(\lesssim\sqrt M\) is [P],
(16), from [D], with polynomial modulus,
including imprimitive characters. Then use
orthogonality again and the residue multiplicity
bound. No character estimate with arbitrary
coefficients on the \(j\)'s is being used.

The number of graph-row vertices counted
with their fixed pair and denominator is
at least \(Q^{.8+.8+.7-o(1)}\). Each
choice of the two observations and fixed
pair gives at most one vertex in that row.
Consequently (25) supplies a set
\(\mathcal Q\) of **distinct** positive
integers such that, after thinning,
\[
   |\mathcal Q|=Q^{1.2+o(1)},\qquad
   q\le C,\quad q=Q^{1.5+o(1)},\quad
              |\mathcal H_q|=Q^{.7+o(1)}
                    \quad(q\in\mathcal Q).                      \tag{26}
\]

## 6. From rows to integer dilations

Set
\[
   B(y)=\sum_{q\in\mathcal Q}e(qy),\qquad
          J=\lfloor N/(8C)\rfloor=Q^{.5+o(1)}.
\]
The nonnegative Fejér kernel
\(\sum_{|j|<J}(1-|j|/J)e(jx)\) is
\(\gg J\) for \(\|x\|\le C/N\). Summed at
\(qX\) over all \(q\in\mathcal Q,\ X\in\mathcal X\)
it gives at least \(Q^{1.2+.7+.5-o(1)}\)
by (26). The zero term costs at most
\(\lesssim Q^{1.2+1.15}\). Discarding signs
after subtracting that term gives
\[
          \sum_{X\in\mathcal X}\sum_{1\le j<J}|B(jX)|
                                             \gtrsim Q^{2.4}.   \tag{27}
\]
We must check that (27) comes from labels at
the fourth-root scale, not just below it.

Keep a dyad \(j\sim P_1\) attaining (27).
Its exponent \(b\) satisfies \(.05\le b\le.5\)
by the trivial bound. Put a unit phase on
each \((X,j)\) to make the summand
nonnegative. Cauchy over the set
\(\mathcal Q\) followed by a smooth majorant
of bandwidth \(C\) gives
\[
       \#\{X,X',j,j':\|jX-j'X'\|\ll 1/C\}
               \gtrsim Q^{4.8}/(|\mathcal Q| C)
               =Q^{2.1+o(1)} .                                  \tag{28}
\]
Indeed the sum of squared exponential sums,
now over all integer frequencies, can be
weighted by a nonnegative Schwartz majorant
of \([0,1]\) at scale \(C\) with compact
Fourier support. Poisson summation costs
\(O(C)\) per displayed collision and zero
outside. This step uses the cardinality in
the first factor and bandwidth in the second,
not the same bound for both.

Apply the integer collision count in [T],
(20)–(21), with \(P_0=P_1,\ B_c=C\),
\(Y'=P_1 C\) in place of \(Y\). We include
the parameters since the observations are
still at resolution \(1/N\), not \(1/Y'\).
For each pair \(X,X'\) use the lattice
\((p,p',pX-p'X'-a)\), \(p,p',a\in\mathbb Z\),
in a centered box of radii fixed multiples
of \(P_1,P_1,1/C\). Select a rank and dyadic
count \(K\) of all lattice points retaining
(28). Rank three is impossible by volume
since \(P_1^2/C=o(1)\). In ranks one and
two, there is a positive denominator \(d\)
satisfying
\[
 \begin{split}
 d&\ll Z_1,\qquad
      \|dX\|,\|dX'\|\ll Z_1/Y',\\
 (Z_1,D_1)&=
 \begin{cases}
       (P_1\sqrt{C/K},\ P_1/K)&\text{rank one},\\
       (P_1^2/K,\ P_1)&\text{rank two}.
 \end{cases}
 \end{split}                                                      \tag{29}
\]
Here \(D_1\) is an upper bound up to
constants for the number of possible \(d\)
at one \(X\). For clarity, the primitive
normal in [T], (20), is obtained by the
short dual vector perpendicular to the line
in rank one, or the projection determinants
of the saturated plane in rank two. Its
first numerator has gcd with \(d\) dividing
the second label, even the second coordinate
of the primitive line generator in rank one.
That coordinate is nonzero because the box
contains an actual collision, and has size
\(O(P_1/K)\). For each possible gcd \(c\)
there are \(O(1+Z_1^2/(c^2Y'))\) primitive
choices by volume or a line. Summing over
\(c\ll D_1\) gives the claimed count since
\(Z_1^2/Y'\le D_1\) up to constants. No
spacing on the scale \(1/Y'\) is needed.

For each \(d\), use (6) with budget
\(Z_1 N/Y'\), increased by subpowers if
needed to dominate \(d\) (as \(Y'\lesssim N\)).
This bounds the count in (28) above by
\[
          \lesssim Q^{1.15} K D_1 Z_1 (N/Y') Q^{-.8}.
\]
In rank one this has upper exponent
\(1.6+b\) since \(K\gg1\); in rank two
it has upper exponent \(.85+2b\).
Thus \(b=.5\) necessarily.

Finally take a dyadic level of \(|B(jX)|\)
retaining the sum exponent 2.4 as a lower
bound. Its exponent is \(.75+\sigma\),
\(0\le\sigma\le.45\), by the pair count
and (26). Thin to \(Q^{1.65-\sigma+o(1)}\)
incidences if necessary. At most
\(\lesssim Q^{1.2-2\sigma}\) cells of \(jX\)
at resolution \(P_1/N\) occur: take one
sample per occupied cell in a bounded number
of separated colors and use the additive
large sieve, with squared bound
\[
       \lesssim (C+N/P_1)|\mathcal Q|\lesssim Q^{2.7}.
\]
By (8) truncate multiplicities at
\(Q^{\sigma+o(1)}\) retaining the incidence
exponent. This is exactly (9), case II,
on the same observations with the original
moving degrees. Section 5 rules it out.
This proves (2) for von Mangoldt weights.

## 7. Returning to the counts

Removing the proper powers of \(k\) in
(1) costs at most
\(\lesssim A\sqrt P\lesssim N^{2/3}\)
both in supremum and squared coefficient
norm, using the divisor bound in the second
estimate. Their fourth moment on the full
circle is thus \(\lesssim N^2\). This
proves the prime assertion in Theorem 1.

For (4) use [W], Sections 8–9, with (2)
on the restricted side and [W], (7), on
the other. The minor product has squared
norm saving half the exponent gain by Cauchy.
All other errors already have squared cost
\(\lesssim N^{7/3}\); they use \(A\) only
up to the cube root as in [W]. The box
projection in [W], Section 9, uses these same
bounds for physical intervals, with auxiliary
Fourier phases fixed on the lists. The bound
(2) is uniform under such twists. This
proves Corollary 2, reducing \(\delta\) to
absorb logarithms and subpowers.

To see (5) explicitly, use
\[
   F_i(x)=\sum_{a\in\mathcal A_i}c_a
                     \sum_{p\le2N/a}^{p\ {\rm prime}}
                         \log(ap)e(apx).
\]
In [P], Section 8, \(F_1\) also includes
the band \([N^{1/5-\kappa},N^{1/5+\kappa}]\)
of prime labels, with coefficient \(4/5\).
That extra wave has fourth moment on
\(\mathfrak d\) saving a fixed power over
\(19/8\) by (2), for instance with
\(\eta=1/50\). Indeed split into dyads and
write \(\log(ap)=\log p+\log a\); for the
second term use partial summation in \(p\)
with \(1/\log p\), keeping \(ap\le2N\)
inside the cut in (1). The short labels
and their logarithms go into the coefficients.
Thus the small fourth moment of the combined
wave in [P], Sections 2 and 8, holds for
\(F_0+F_1\) as now defined. Each wave
separately has fourth moment
\(\lesssim N^{19/8}\) there. Factoring
\(F_0+F_1\) proves [P], (17), with this
one-band choice. Section 9 of [P] recovers
the main terms with the labels in precisely
those waves: the major arc error, completion,
rounding and proper-power estimates there are
uniform on this restriction, using the same
absolute coefficient bounds and upper label
size. This proves (5).

## 8. Inputs and distinctions

* [D] External primitive Dirichlet critical-line
  theorem including conductor one, OpenAI
  family 384 at commit
  0a7d702ba75db81ba09de7600adeefcd637588c1.
  In addition to the earlier local estimates,
  it is used in (25) via [P]. We did not
  rebuild it.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and
  T. Yang, *A mean-square estimate for the
  binary Goldbach problem under Dirichlet GRH*,
  Hexagon 2612.01454v1. See Theorem 1.1 and
  Sections 1.1, 2–6. The project at commit
  af617a84fae60f3c40e6e54e99ffe2a9232678f4
  adds Z. Wang as fourth author. The ordinary
  \(19/8\) bound, underlying bilinear lattice
  test, extraction, exchange graph, lift and
  path bounds are theirs. Their Section 1.1
  identifies a boundary in the power
  inequalities, not a lower bound for the
  prime sum.
* [31] and [34] Research attachments in
  the public repository of [Z],
  `czynb666/goldbach-19-8`, commit
  a1e203b0e313cec3c4027392e8e6724ce1237891
  (12 December 2026), under
  `research/notes/codex/teams/`.
  [31] `C31/ROWPAIRS.md.txt` treats the
  direct five-group endpoint and also states
  applicability to the equal five-factor
  clipped Vaughan endpoint. It compares
  common edges across rows in one graph.
  [34] `C34/ROW-INTERSECTION.md.txt`
  treats the five-group equality under the
  preceding project reduction, using common
  vertices in one graph (lines 72–177).
  These are separately archived research
  notes, not claims attributed to the
  principal theorem of [Z]. Both distinguish
  the remaining four-group problem.
* [31a] At the same pin and under the same
  directory, `C31/L5-R4.md.txt`, Section 8
  (lines 455–527), already compares different
  lifting pairs on a common original
  denominator and uses a full integer interval
  in a character majorant. Its Sections 7–8
  discuss a quantitative five-group threshold
  \(451/95\) in base \(Q\); see also
  `C34/S6f.md.txt`, Sections 3–5.
  We do not assert a stronger quantitative
  threshold. For the prior exclusion of quarter
  atoms in a four-group direct endpoint see
  `C31/L4-R5.md.txt`, Sections 1–5; those
  quarters have exponent \(1/4\) in base \(Q\),
  not in base \(N\).
* [P] Note 80, *A positive semiprime comparison
  for the ordinary Goldbach error*, SHA-256
  35af037ecb7d2c2c6b8bc97d8c1dd0bfedc9198b8ebe3b27f11964512719b7ab,
  especially Sections 7–9.
* [A] Note 81, *A power saving on sparse
  progressions for the binary Goldbach mean
  square*, SHA-256
  26364faa2d08a217eba3bfff87c5f836427296eada66dff92c4bc991ba6ed466,
  Sections 5 and 7–9. The mixed graph there
  has prime fixed labels from a further
  prime extraction, not the integer labels
  forced by (26)–(29).
* [W] Note 82r1, *Where an arbitrary short
  weight can affect the binary Goldbach mean
  square*, SHA-256
  9e8c7bed0353478de16786f7f7e5d813fef4996bb9d2ed9e1b121497b07ecd3d,
  Theorems 1–2 and Sections 2–4, 8–9.
  Its (22) similarly uses the complete flat
  interval as a majorant for a congruence.
* [T] Note 83, *Square-root dependence on
  progression length in the signed B22
  problem*, SHA-256
  f6d314fb4e4bdbe000b8f78537acf098c380b359b74bac3fb9463c3949350581,
  Section 5 for integer-label collision counts.
* [F] Note 84, *A quantitative saving on long
  progressions for the binary Goldbach error*,
  SHA-256
  eeca6f20e2c1335f3e40f1acde6ceb477dbd8d265f824fedf3bd37a501ae3656,
  Sections 5–8. We use the sampling and path
  calculations at the specified exponents,
  not a strict saving from the progression
  estimate at full length.

This is an analytic paper argument. Our
alternative uses the inverse step (27)–(29)
on the projected rows to produce a second family of labels
while retaining the first, and keeps the
residue coordinate for the lifted integer
labels. It does not exclude a four-group
endpoint, lower the full ordinary exponent,
prove any pointwise bound of the required
size, or settle the B22 signed problem.

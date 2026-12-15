# The off-diagonal exponent is sharp for the original B22 arcs

**Research note 67.** 15 December 2026 UTC. AI-assisted paper draft.

With the external Dirichlet input [D], we give signed first
moments on two explicit subfamilies of the separated
von Mangoldt integral. One uses a fixed unequal pair of
target gcds; the other has equal target gcds but a different
common gcd. Their bias comes from the actual radii of the
deleted arcs. It makes the squared exponent \(7/3\) in
Notes 65 and 66 sharp in their respective classes, even
on unmarked labels with actual amplitudes one. This is a
lower bound with extra label restrictions, not on the
complete bilateral sum or on a count of nonrepresentations.

## 1. The two fixed classes

Put \(e(t)=\exp(2\pi i t)\), \(N\le n\le2N\) integral,
\(Y=N^{1/3}, Z=N^{1/16}, L=1+\log N\). Use
\[
 Q_n=\lfloor n^{1/3}\rfloor,\quad U_n=\lfloor n^{1/16}\rfloor,
 \qquad \gamma_n=256Q_n\lfloor\log_2(n+2)\rfloor^2/n .
\]
On the unit circle with mass one, remove the arcs about
reduced \(r/q\), \(q\le Q_n\), of radius \(\gamma_n/q\).
Call their union \(W_n\) and put \(J_n=1-{\bf1}_{W_n}\).
Use the short coefficient and the deep kernel
\[
 \begin{split}
 \alpha_n(a)&=-\sum_{d\mid a,\ d\le U_n}\mu(d),\\
 T_n(a,b)&=\int_{\mathbb T} J_n(\theta)e(-n\theta)
     \sum_{U_n<k\le n/a}\Lambda(k)e(ak\theta)
     \sum_{U_n<l\le n/b}\Lambda(l)e(bl\theta)\,d\theta .
 \end{split}                                                     \tag{1}
\]
These are the original moving cutoff, both physical
prefixes and the full offset convention of [T], (1),
on its \((\Lambda,\Lambda)\) branch.

In the following lists \(t,u,p,v,s\) are **primes**:
\[
 \begin{split}
  {\cal A}&=\{3tp: .6Z<t\le .7Z,\quad N^{.23}<p\le N^{.24}\},\\
  {\cal B}_0&=\{s:N^{.255}<s\le N^{.26}\},\\
  {\cal B}_2&=\{3uv: .8Z<u\le .9Z,\quad N^{.19}<v\le N^{.195}\}.
 \end{split}                                                     \tag{2}
\]
Subscripts denote the target residue modulo 6; write
\(\mathcal N_z=\{N\le n\le 2N:n\equiv z\bmod 6\}\) for
\(z=0,2\). In the order \(((a,b),(a,n),(b,n))\) take
\[
       \mathfrak c_0=(1,3,1),\qquad \mathfrak c_2=(3,1,1).
\]
Parentheses within the triple denote gcd. Write
\(H(\mathcal A)=\sum_{a\in\mathcal A}1/a\) and similarly
for other lists. Define on \(\mathcal N_z\)
\[
  X_z(n)=\sum_{\substack{a\in{\cal A},\ b\in{\cal B}_z\\
                   ((a,b),(a,n),(b,n))=\mathfrak c_z}}
                         \alpha_n(a)\alpha_n(b)T_n(a,b).        \tag{3}
\]
These quantities are real by reflection on the circle.

**Theorem 1.** With [D], for the above two choices,
\[
 \begin{split}
  \sum_{n\in\mathcal N_z}X_z(n)
   &= {C_z\over\pi^2} H({\cal A})H({\cal B}_z)
                 \sum_{n\in\mathcal N_z}{1\over\gamma_n}
                      +O(N^{5/3-1/200}),\\
  C_0&=36,\qquad C_2=-66 .
 \end{split}                                                     \tag{4}
\]
In particular, putting \(b_0=3,b_2=4\),
\[
 {N^{7/3}\over L^{2b_z}}\ll
       \sum_{n\in\mathcal N_z}|X_z(n)|^2
                         \ll_\epsilon N^{7/3+\epsilon} .         \tag{5}
\]
For some constant \(c>0\), for each \(\epsilon>0\) and
all large \(N\), at least \(N^{1-\epsilon}\) targets in
\(\mathcal N_z\) satisfy
\[
            {\rm sgn}(C_z)X_z(n)\ge cN^{2/3}/L^{b_z}.             \tag{6}
\]
This need not be a positive proportion.

Indeed the prime number theorem and partial summation give
\(H(\mathcal A)\asymp L^{-1}, H(\mathcal B_0)\asymp1,
H(\mathcal B_2)\asymp L^{-1}\). Each product in (2)
has a unique indicated factorization for large \(N\).
A fixed multiplicative interval of primes at \(Z\)
has reciprocal sum of order \(1/L\); between two
different fixed positive powers of \(N\) the sum tends
to the log of the ratio of exponents.
Also \(\gamma_n^{-1}\asymp N^{2/3}/L^2\). Thus (4)
and Cauchy give the lower bounds in (5).

Here are the precise admissibility checks for the upper
bounds. In (2) all labels are in \((n^{1/4},Q_n]\) for
large \(N\), and \(\log(a/b)\gg\log N\), more than the
separation \((1+\log n)^{3/50}\). The labels occupy no
marking bands of Note 61 at any fixed band parameter:
3 is below the bands, and every other prime has logarithm
of order \(L\), exceeding the largest band scale
\(O(L^{1/2-\eta/8})\) for parameter \(0<\eta<1\).
On \(3tp\) the only divisors up to \(U_n\) are \(1,3,t\);
similarly on \(3uv\). Hence
\(\alpha_n=1\) on both these lists, and \(-1\) on
\(\mathcal B_0\). All pass the actual clipping tests.

The common gcd of the labels is automatic in either
list pair, so for \(z=0\) the unequal target gcds already
suffice in [P], (2). For \(z=2\) use [T], (2), since
\(3\nmid n\). A single record per selected label and
one box suffice, keeping only the indicated targets
after the upper bound. These results give the right
side of (5). Subtracting the contribution below the
threshold in (6) with small \(c\), using the sign in
(4), then applying Cauchy with (5) proves (6), taking
the upper-bound power loss smaller than \(\epsilon\).
In particular the obstruction is not just a large
absolute mass before summing the signs of the kernel.

## 2. Progressions of targets and local estimates

Use \(A_*=N^{.31}, B_*=N^{.27}\) as loose upper bounds for
the two label sizes. Put \(a^\flat=tp\) on \(\mathcal A\),
\(b^\flat=s\) on \(\mathcal B_0\) and \(b^\flat=uv\) on
\(\mathcal B_2\). The residual target tests in (3) are
exactly \((a^\flat,n)=(b^\flat,n)=1\).
For a fixed \(z\) let \(i\) run over all possible divisors
of \(a^\flat\), and \(j\) over divisors of \(b^\flat\).
They are squarefree, with \((i,j)=(ij,6)=1\).
Define
\[
 \begin{split}
 \mathcal A_i&=\{a\in\mathcal A:i\mid a^\flat\},\quad
          H_i=H(\mathcal A_i),\\
 S_{i,n}(\theta)&=\sum_{a\in\mathcal A_i}
                 \sum_{U_n<k\le n/a}\Lambda(k)e(ak\theta).
 \end{split}
\]
Use primes on \(H'_j,S'_{j,n}\) for the other side on
\(\mathcal B_{z,j}\), defined in the same way.
The product sign in (3) is \(\sigma_0=-1,\ \sigma_2=1\).
Möbius inversion contributes
\(\sigma_z\mu(i)\mu(j)\) on \(n\in\mathcal N_z,\ ij\mid n\),
a single progression of step \(6ij\). We have
\[
 H_i\ll L/i,\quad H'_j\ll L/j,\quad
 \sum_i H_i=4H(\mathcal A),\qquad
 \sum_j H'_j\le4H(\mathcal B_z).                                  \tag{7}
\]
We use \(\lesssim\) for a bound allowing
\(O_\epsilon(N^\epsilon)\) for every \(\epsilon>0\), with
constants uniform in all indices.

In the full circle integral the \(z=2\) contribution is
zero since both frequencies are multiples of 3. For \(z=0\)
the equation \(ak+bl=n\) requires \(3\mid l\), so a nonzero
term forces \(l\) to be a power of 3. After choosing \(b,l\),
there are only divisor-many factorizations of the positive
remainder. Before inversion the full circle therefore
costs \(\lesssim NB_*\) in the first moment. It suffices
to estimate the **negative** of the \(W_n\) integral.

Put \(Q^+=Q_{2N},\ \Gamma=\max\gamma_n\ll L^2Y/N\).
The enlarged arcs of radii \(\Gamma/q\) through \(Q^+\)
are disjoint for large \(N\). For each reduced \(r/q\)
on this list and \(|\beta|\le\Gamma/q\), write
\[
 \begin{split}
 S_{i,n}(r/q+\beta)&=K_{i,q} H_n^*(\beta)+E_i(r,q,\beta)+R_i(r,q,\beta),\\
 H_n^*(\beta)&=\int_0^n e(\beta x)\,dx,\qquad
 K_{i,q}=\sum_{a\in\mathcal A_i}
                  {\mu(q/(q,a))\over a\varphi(q/(q,a))}.
 \end{split}                                                     \tag{8}
\]
The errors also depend on \(n\). Uniformly, with
\(1\le T\le 2+2N\Gamma/q\), we may arrange
\[
 \begin{split}
 |K_{i,q}|&\lesssim {(q,i)\over iq},\qquad
 |E_i|\lesssim N^{2/3}/\sqrt i,\qquad |R_i|\lesssim N^{.62}/i,\\
 \sum_{r\bmod q}^*\int_{|\beta|\le T/N}
              |E_i(r,q,\beta)|^2\,d\beta
                &\lesssim (A_*+q T)/i .
 \end{split}                                                     \tag{9}
\]
Use the same formulas for the other side with \(j,B_*\).
In the integrated bound use (8) on the enlarged range
if necessary.

To check (9), the first estimate follows by summing
\((q,a)/a\) on multiples of \(i\) as in [T], (8).
Decompose \(a,k\) dyadically at scales \(A,P\).
For \(P\ge A/i\) apply the local estimates in the
proof of [T], Section 2, with divisor \(i\).
In detail, after \(a=ia'\), at scale \(M=\lceil N/i\rceil\),
the reduced denominator becomes \(s=q/(q,i)\). The ratio
\(s/(s,a')=q/(q,a)\) gives the indicated multiplier.
Use [S], (7), as in [T], with all numerators, the physical
frequency restriction and the outer half-integer model.
For the integrated estimate the change of variable in
\(\beta\) and numerator multiplicity cost
\[
      \lesssim {(q,i)\over i}
           (A/i+s(1+MiT/N))\ll (A_*+qT)/i .
\]
The pointwise squared error costs
\(\lesssim M(A/i+s(1+Mi|\beta|))\lesssim N^{4/3}/i\).
Use these errors for \(E_i\). Short dyads \(P<A/i\)
cost \(\lesssim A_*^2/i^2\) trivially, including their
continuous models. Summing the full continuous models
over all dyads returns (8) up to an error
\(O((1+U_n)A_*/i)\), since allowing the initial real
segment, and changing the upper half-integer physical
endpoint to \(n\), costs \(O(1+U_n)\) per label.
Both errors fit \(R_i\). All dyad costs are logarithmic.
This proves (9).

## 3. Which rational centers survive averaging?

First let \(q\nmid 6ij\). On the progression of Section 2
partial sums of \(e(-n(r/q+\beta))\) are bounded by
\(O(1)/\|6ij r/q\|\), using distance to the nearest integer.
Indeed \(6ij\Gamma=o(1)\) by the choices of \(A_*,B_*\),
while \(\|6ij r/q\|\ge1/q\). Uniformly,
\[
             \sum_{r\bmod q}^* {1\over\|6ij r/q\|}\ll qL          \tag{10}
\]
by grouping nonzero residues modulo \(q/(q,6ij)\).

On this same progression the total variation in \(n\) of
\(S_{i,n}(\theta)\), for fixed \(\theta\), is
\(\lesssim N/i\): each label and long index enter on at
most one interval of targets, and their total absolute
weight is at most \(2NLH_i\) up to an absolute constant.
The test \(q\le Q_n,\ q|\beta|\le\gamma_n\) is a union
of \(O(Y)\) intervals, by first fixing \(Q_n\) and the
base-two logarithm floor. By (8)–(9) we may bound the
wave, up to \(N^\epsilon\), by
\[
       B_i(\beta)= {N^{2/3}\over\sqrt i}
            + {N(q,i)\over iq(1+N|\beta|)} .
\]
Thus partial summation and (10) bound the first moment
from these centers, for fixed \(i,j\), by
\[
 \lesssim \sum_{q\le Q^+}q\int_{|\beta|\le\Gamma/q}
 \left({N\over i} B_j+{N\over j} B_i+Y B_iB_j\right)\,d\beta
                   \lesssim {N^{4/3}\over\sqrt{ij}} .           \tag{11}
\]
For the last step, with the same ranges,
\[
  \sum_q q\int B_i\lesssim N^{1/3}/\sqrt i,\qquad
  \sum_q q\int B_i^2\lesssim N/i .
\]
Indeed the constant parts use \(Q^+\Gamma\ll L^2N^{-1/3}\);
the other parts use
\(\sum_{q\le Q^+}(q,i)\lesssim Y\) and
\(\sum_{q\le Q^+}(q,i)^2/q\lesssim i\) by divisor summation.
Use Cauchy on the product. Summing (11) costs
\[
          \lesssim N^{4/3}\sqrt{A_* B_*}
                         =N^{4/3+.29} \quad
            \text{up to the same power losses}.                 \tag{12}
\]
This step retains rather than freezes the moving arcs,
the lower cut and both physical prefixes.

Now let \(q\mid6ij\), still \(q\le Q_n\). We may use just
the two principal terms of (8) with total error
\(\lesssim N^{1.655}\) over the entire first moment.
Here are details of that precision. Work at one \(n,i,j,q\)
and split \(1+N|\beta|\) into dyads of size \(T\).
Write \(M_i=K_{i,q}H_n^*(\beta)\), and use a prime
on the opposite wave. The integral of \(|M'_j|^2\)
on a dyad summed over reduced numerators costs
\(\lesssim N/(qT)\). Hence the absolute mixed cost with
\(E_i\) is
\[
         \lesssim \sqrt{N(1+A_* /(qT))}\ll N^{.655}
\]
by (9), and similarly in reverse. Terms with both \(E\)'s
cost \(\lesssim Y\). Pairing \(R_i\) with \(M'_j\)
costs \(\lesssim N^{.62}\) by the corresponding integral
of the absolute first power of \(M'_j\), which is
\(\lesssim1\). The other pairings involving \(R\) give
at most \(\lesssim N^{.62} N^{2/3}\Gamma\lesssim N^{.62}\).
There are boundedly many \(q\mid6ij\) for fixed \(i,j\),
and \(O(N/(ij))\) permitted targets. Summation proves
the stated error. Thus only the principal terms at these
resonant denominators remain.

## 4. Endpoint bias

Write \(q=hd\) with \(h\mid6,\ d\mid ij\).
For \(c_q(n)=\sum_{r\bmod q}^* e(-nr/q)\), one has exactly
\[
  c_q(n)K_{i,q}K'_{j,q}
             =H_iH'_j\mu(d)\epsilon_h,\qquad
  (\epsilon_1,\epsilon_2,\epsilon_3,\epsilon_6)=(1,1,-1,-1).
                                                                    \tag{13}
\]
In fact all lists are odd and all targets even, giving
local factor one at 2. At 3, when \(z=0\), the target and
only the left label are multiples of 3, giving
\(2\cdot1\cdot(-1/2)=-1\). When \(z=2\), both labels
but not the target are multiples of 3, giving \(-1\)
again. Each prime dividing \(d\) divides the target and
precisely one of the two labels by the disjoint prime
ranges. Its Ramanujan factor cancels the totient in
the other label's multiplier, leaving a minus sign.

There is a power gap at the denominator cutoff. More
precisely, for all sufficiently large \(N\), each divisor
\(d\mid ij\) is either \(\le N^{13/40}\) or \(>Q^+\).
To check this, bound the sizes by their exponents in \(N\);
the \(t,u\) exponents are \(1/16+O(1/\log N)\). The left
divisor types are \(1,t,p,tp\). In the following table
each entry counts the right divisor types yielding the
small range:
\[
 \begin{array}{c|c|rrrr|c}
 z&\text{right types}&1&t&p&tp&\text{total}\\ \hline
 0&1,s&2&2&1&1&6\\
 2&1,u,v,uv&4&4&2&1&11
 \end{array}                                                     \tag{14}
\]
For instance \(t s\) has exponent at most
\(.3225+o(1)\), and \(tuv\) at most \(.32+o(1)\);
among excluded products \(tpu\) already has exponent
at least \(.355+o(1)\), and the others are larger.
These are all possible types since each \(d\) splits
uniquely into a divisor from each side. All four \(hd\)
are included for small \(d\); none is included otherwise.

For \(R>0\), one has
\[
 \int_{-R}^R e(-n\beta)H_n^*(\beta)^2\,d\beta
             = n-{1\over\pi^2R}+O(1/(nR^2)).                    \tag{15}
\]
The integrand is \(\sin^2(\pi n\beta)/(\pi\beta)^2\).
The full integral is \(n\) by Plancherel, and one
integration by parts on the cosine in the tail suffices.
Use \(R=\gamma_n/(hd)\) in (15). In the small range
\(nR\gg N^{1/120}\). As
\(\sum_{h\mid6}\epsilon_h=0\) but
\(\sum_{h\mid6}h\epsilon_h=-6\), the sum of these
integrals weighted by \(\epsilon_h\) equals
\[
               {6d\over\pi^2\gamma_n}
                   +O(N^{-1/120}d/\gamma_n).                   \tag{16}
\]
The nonzero term uses the unequal radii; a common full
integral would give only the exact cancellation.

Let \(W_z^*=\sum_{n\in\mathcal N_z}1/\gamma_n\).
Since \(ij\) is coprime to 6,
\[
 \sum_{\substack{n\in\mathcal N_z\\ij\mid n}}{1\over\gamma_n}
                      ={W_z^*\over ij}+O(N^{2/3}).              \tag{17}
\]
Indeed \(1/\gamma_n\) has supremum and total variation
\(O(N^{2/3})\) on the full interval, being a constant
times \(n\) times a decreasing factor of order at most
\(N^{-1/3}\). Partial summation uses a counting error of
at most one on prefixes within the progression modulo 6.

Combine (13)–(17), including the inversion and the
minus sign from passing to the deleted arcs. Up to
\(O(N^{5/3-1/200})\) the resulting first moment is
\[
 {-6\sigma_z W_z^*\over \pi^2}
       \sum_{i,j} H_iH'_j\mu(i)\mu(j)
       \sum_{\substack{d\mid ij\\d\le N^{13/40}}}
                         \mu(d){d\over ij}.                    \tag{18}
\]
Indeed (12) and the bound in Section 3 with exponent
\(1.655<5/3-1/200\) fit the error. The error in (16)
costs \(O(N^{-1/120}N^{5/3})\) by the trivial bound for
the number of targets, \(d/(ij)\le1\), (7) and the bounded
divisor counts. The error in (17) costs at most
\(O(N^{2/3+13/40})\) by (7).

A proper divisor \(d\mid ij\) has \(d/(ij)\ll N^{-1/16}\)
by (2), so these terms fit the error as well. For \(d=ij\)
all three Möbius factors in (18) multiply to one.
On opening \(H_iH'_j\), every pair of labels occurs six
or eleven times according to (14), each time with the
same reciprocal weight. This gives the constants in (4)
and completes the proof.

## 5. Sources and limits

* [T] Research note 66, *Three simultaneous gcd tests in
  the signed B22 integrals*, frozen Markdown SHA-256
  2e624ec8f7d442bfc77013b2063e5cd583de6969ba33e1a657294934907118f5.
  [P] Note 65, *Divisor classes of the target in the two
  signed B22 integrals*, SHA-256
  692ace5a107330c81b0bd01f29f0d8c0da30cfeca7f6e4de4fae1df073820897.
  They give the matching upper exponents. Note 61 gives
  the marking and amplitude conventions.
* [S] Note 64, revision 1, *A scale-weighted mean square
  for the signed B22 integrals*, SHA-256
  2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f.
  We use the local estimate in Section 2 there via [T].
  [D] is the external primitive Dirichlet critical-line
  theorem including conductor one, OpenAI family 384,
  commit 0a7d702ba75db81ba09de7600adeefcd637588c1 as in [S].
  This external input is not rebuilt in this note.

The result is for the signed deep integral on the explicit
sublists (2). The two signs concern different sublists
and different target residues. No lower bound is asserted
for the complete sum with no further restrictions, the
Vaughan branch, or the diagonal. There is no obstruction
here to an estimate \(o(n)\) for all sufficiently large
even targets.

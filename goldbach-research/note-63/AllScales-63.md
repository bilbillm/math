# An all-scale Diophantine restriction for the signed B22 integrals

**Research note 63.** 15 December 2026 UTC. AI-assisted paper draft.
Using the external primitive Dirichlet critical-line theorem [D],
we can delete the neighborhoods of all reduced fractions of
denominators up to \(n\), with radii \(\Delta/s^2\) at denominator
\(s\). Only the added region is being discarded from the original
B22 integrals. The neighborhoods overlap; we estimate their union,
not just a sum with multiplicity. Both original long weights and
bounded-complexity label tests are permitted. The remaining angles
admit no especially good rational approximation at any of the
specified scales. We do not estimate the full signed integral
on that remainder.

## 1. Result

Use \(e(x)=\exp(2\pi i x)\) and normalized Lebesgue measure on
\(\mathbb T=\mathbb R/\mathbb Z\); \(\|x\|\) is distance to the
nearest integer. Let \(n\) be a large even integer and set
\[
 \begin{split}
 L&=1+\log n,\qquad U=\lfloor n^{1/16}\rfloor,\quad
 Q=\lfloor n^{1/3}\rfloor,\quad H=256Q\lfloor\log_2(n+2)\rfloor^2,\\
 P&=U\lfloor n^{111/256}\rfloor\le n^{127/256},
                  \qquad d_a=\lfloor\sqrt{P/a}\rfloor .
 \end{split}
\]
For \(n^{1/4}<a\le Q\) put
\[
 \begin{split}
 F_a^R(\theta)&=\sum_{U<l\le n/a} R(a,l)e(al\theta),\\
 R(a,l)&=\Lambda(l)\quad\text{or}\quad
 V(a,l)=(\mu_{>d_a}*\Lambda_{>d_a}*{\bf1})(l).
 \end{split}                                                     \tag{1}
\]
Both truncations are strict. Use independent choices \(R,R'\)
of (1), with the same label range on each side. Take any
\(|u_a|\le\tau(a), |v_b|\le\tau(b)\), where \(\tau\) counts
divisors, and a gate \(\mathcal B\) formed by at most \(j\)
comparisons of real functions of individual labels:
\(f(a)<g(b)\) or \(f(a)\le g(b)\), in conjunction.
A bounded union can be handled by inclusion-exclusion.
All data may depend on \(n\). Write
\[
 D(E)=\sum_{a,b:\mathcal B}u_av_b
        \int_E F_a^R(\theta)F_b^{R'}(\theta)e(-n\theta)d\theta .
\]
For reduced fractions on the circle, counted once, write
\[
 \begin{split}
 W(D_0,B)&=\bigcup_{s\le D_0}\bigcup_{r\bmod s}^{*}
           \{\theta:\|\theta-r/s\|\le B/(sn)\},\quad W=W(Q,H),\\
 \mathcal G_\Delta&=\bigcup_{s\le n}\bigcup_{r\bmod s}^{*}
           \{\theta:\|\theta-r/s\|\le\Delta/s^2\},\\
 \mathcal D_\Delta&=\mathbb T\setminus\mathcal G_\Delta
       =\{\theta:s\|s\theta\|>\Delta\text{ for every }1\le s\le n\}.
 \end{split}                                                     \tag{2}
\]
The last equality follows by reducing fractions; the radius only
grows on reduction.

**Theorem 1.** Using [D], uniformly for
\(n^{-1/1024}\le\Delta\le1/8\), we have
\(W\subset\mathcal G_\Delta\) and
\[
    |D(\mathbb T\setminus W)-D(\mathcal D_\Delta)|
     =|D(\mathcal G_\Delta\setminus W)|
                         \ll_j n\sqrt\Delta\, L^{50+j}.           \tag{3}
\]
The exponent on \(L\) is not optimized. In particular one can
take \(\Delta=L^{-2(J+50+j)}\) for any fixed \(J>0\) to get
\(O_j(n L^{-J})\), or a fixed small negative power of \(n\)
for a power error. These statements give a new restriction
on the still open \(o(n)\) problem, not its solution.

The original short coefficient
\(\alpha(a)=-\sum_{d\mid a,\ d\le U}\mu(d)\) satisfies the bound.
The two strict orientations of
\(|\log(b/a)|>L^{3/50}\) are allowed. So are any individual
label filters, and a product test
\(|\alpha(a)\alpha(b)|\le C\), by one comparison with the
zero case separated off. This includes the filtered expression
from Note 61; (3) does not itself prove that filtering theorem.
The label cap and both moving Vaughan cutoffs in (1) stay unchanged.

For comparison with the rectangular system in Note 62, any
\(W(K,K)\) lies in \(\mathcal G_\Delta\) when \(K^2\le n\Delta\)
and \(K\le n\). Mere inclusion does not imply a signed estimate.
We will also prove the following directly.

**Corollary 2.** Using [D], for any fixed \(1/3<\kappa<1/2\)
and \(K=\lfloor n^\kappa\rfloor\),
\[
                       |D(W(K,K)\setminus W)|
                                \ll_{j,\kappa} n^{1-c_\kappa}
\]
for some \(c_\kappa>0\). Note 62 avoided [D] but required
\(\kappa<2/5\) and did not have these general label tests.

**Corollary 3 (ordinary Goldbach weight).** Write
\(T_n(\theta)=\sum_{l\le n}\Lambda(l)e(l\theta)\) and
\(\mathfrak S(n)=\sum_{s\ge1}\mu^2(s)c_s(n)/\varphi(s)^2\),
where \(c_s(n)=\sum_{r\bmod s}^* e(-nr/s)\). Using [D], in
the range of Theorem 1,
\[
 \int_{\mathcal G_\Delta} T_n(\theta)^2 e(-n\theta)d\theta
             = n\mathfrak S(n)+O(n\sqrt\Delta\,L^{50}).           \tag{4}
\]
Thus the classical ordered von Mangoldt discrepancy, including
prime powers, is given up to that error by the integral on
\(\mathcal D_\Delta\). The novelty sought here is not a classical
local major-arc bound. See Section 7 for the close antecedents.

## 2. The one analytic input and uniform twists

[D] is the primitive Dirichlet critical-line theorem, including
the primitive principal character of conductor one. In particular
\(L(z,\chi)\ne0\) for \(\Re z>1/2\) away from the principal
pole, also for induced characters since omitted Euler factors can
have zeros only on \(\Re z=0\). We need the following uniform
consequence. For \(d\le n\), \(\chi\bmod d\), \(|t|\le n^{30}\),
\(1\le X\le n\), and an integer interval \(I\subset[X,2X)\)
with corresponding real interval \(\widetilde I\) between the
outer half-integers, we have
\[
 \sum_{l\in I}\Lambda(l)\chi(l)(l/X)^{it}
      ={\bf1}_{\chi=\chi_0}\int_{\widetilde I}(x/X)^{it}dx
                                              +O(\sqrt X L^4).   \tag{5}
\]
For an empty interval both terms are zero.

Here are details keeping the logarithmic cost explicit.
Normalize the principal \(L\)-function by multiplying by
\((z-1)/(z+1)\), leaving nonprincipal functions unchanged; call
the result \(G(z)\). On the disk about \(2+i\tau\) of radius
\(3/2-1/(4L)\), \(|\tau|\le 2n^{60}\), \(G\) is analytic,
nonvanishing and polynomially bounded in \(n\). For the last
assertion use partial summation after subtracting the periodic
mean (partial sums \(O(d)\)); the mean part uses the elementary
continuation of \(\zeta\) in \(\Re z>0\) by the fractional-part
integral. At the center choose the logarithm bounded by the
Euler product and the bounded correction there.
Borel–Carathéodory on radius \(3/2-1/(2L)\) gives
\(|\log G|\ll L^2\). Cauchy on disks of radius \(1/(4L)\)
then gives \(G'/G\ll L^3\) on \(1/2+1/L\le\Re z\le2\)
in the required height range, varying the center.

For each outer half-integer apply truncated Perron to
\(-L'/L(z-it,\chi)\) on the line 2 at height \(n^{60}\).
The truncation error is \(O(n^3/n^{60})\) by the standard
kernel bound with the absolute log gap \(\gg1/n\) at a
half-integer. Shift to \(1/2+1/L\), crossing only the possible
pole at \(1+it\). The horizontal segments are negligible and
the new line costs \(O(\sqrt X L^4)\) by the preceding bound
and the logarithmic integral of \(1/|z|\). Subtraction of the
endpoints gives (5).

## 3. A weighted local approximation

First use the von Mangoldt wave
\[
        S(\theta)=\sum_{1\le a\le Q}u_a
                  \sum_{l\in J,\ al\le n}\Lambda(l)e(al\theta)
\]
for any interval \(J\subset[1,n]\), taking unused labels to
have weight zero. This includes both the required wave and
\(T_n\). We decompose for \((r,s)=1,\ 1\le s\le n\)
\[
        S(r/s+\beta)=M_s(\beta)+E_s(r,\beta).
\]
The main term is independent of the numerator. For any
\(n^{-1/512}\le\eta\le1/8\), we will prove
\[
 \begin{split}
 |M_s(\beta)|&\ll
       L^4\tau(s)^2\,{n\over s(1+n|\beta|)},\\
 \sum_{s\le n}\sum_{r\bmod s}^{*}
       \int_{|\beta|\le\eta/s^2}|E_s(r,\beta)|^2d\beta
               &\ll n\eta L^{36}. 
 \end{split}                                                     \tag{6}
\]
The estimate holds **with multiplicity**, even when the arcs
overlap.

Take dyads \(a\in[A,2A),\ l\in I=J\cap[X,2X)\), with
\(N=AX\le n\), and group by \(g=(a,s),\ d=s/g\).
We omit empty groups. Removing powers of primes dividing \(d\)
from the long sum costs \(O(Q L^3)\) pointwise for the entire
wave: at each label there are at most \(O(L)\) primes, each
contributing \(O(L)\), and \(\sum_{a\le Q}\tau(a)\ll QL\).
Their squared integral in (6) is \(O(Q^2\eta L^7)\), using
\(\sum_{s\le n}\varphi(s)/s^2\ll L\).

For the units, put
\[
 C_\chi(r)={1\over\varphi(d)}
            \sum_{z\bmod d}^{*} e(rz/d)\overline{\chi(z)} .
\]
The rational phase becomes
\(\sum_{\chi\bmod d} C_\chi(r)\chi(a/g)\chi(l)\).
For reduced \(r\bmod s\), \(C_{\chi_0}(r)=\mu(d)/\varphi(d)\).
For bounds on errors we extend the numerator sum to all
residues modulo \(s\) **after** this main term is separated;
the auxiliary coefficients satisfy
\[
 \sum_{r\bmod s} C_\chi(r)\overline{C_{\chi'}(r)}
                      ={s\over\varphi(d)}{\bf1}_{\chi=\chi'}.    \tag{7}
\]

To handle the product cut, use a smooth \(0\le h_n\le1\) in
the log product, equal to \({\bf1}_{m\le n}\) at \(\log m\)
for integral \(1\le m\le4n\). Use a cutoff at
\(\log(n+1/2)\), convolve at radius \(n^{-3}\) with a fixed
smooth nonnegative unit-mass bump, and use a lower cutoff at
\(-2\) to ensure compact support. Thus total variation is
\(O(1)\); Fourier inversion writes it as a superposition of
\(m^{iv}\) of total absolute mass \(O(L)\), with negligible
tail \(O(n^{-100})\) for \(|v|>n^{12}\). Indeed the transform
is \(O(\min(L,1/|v|))\) with arbitrary further decay in
\(|v|/n^3\). These approximations also hold at positive real
products in the indicated domain for the smoothed function.

Use a fixed smooth compactly supported \(\psi\) equal to 1
on \([0,\log4]\). Inverting
\[
       G(t,\lambda)=\int\psi(u)e(\lambda e^u)e^{-itu}du,\qquad
                         \lambda=N\beta,
\]
at \(u=\log(al/N)\) separates the remaining phase. For
\(|\lambda|\le n\), the tail at \(|t|>n^{12}\) is negligible
by repeated integration by parts. At fixed \(v,t\), apart from
constants of modulus one, the two character sums are
\[
 A_\chi(t)=\sum_{(a,s)=g}u_a a^{iv}\chi(a/g)(a/A)^{it},
 \qquad
 \sum_{l\in I}\Lambda(l)\chi(l)(l/X)^{i(t+v)}.
\]
All dyad restrictions are implicit. Replace the latter by
(5). In the main term invert both transforms back; equivalently
replace the inner sum on that branch by an integral before
the two inversions. The fixed bump \(\psi(\log(ax/N))\) is
kept in this integral at real endpoints. Thus the contribution
to \(M_s\) is
\[
 {\mu(d)\over\varphi(d)}
   \sum_{(a,s)=g} u_a
     \int_{\widetilde I}\psi(\log(ax/N))h_n(\log(ax))
                                       e(\beta ax)\,dx.          \tag{8}
\]
We may and do choose \(\psi\) identically 1 on
\([-\log2,\log4]\), so even the lower half-integer is covered.
The tails in these inversions are negligible also for (8).
Bounded variation gives \(O(X/(1+N|\beta|))\) for each integral.
Since \(\sum_{a\asymp A,\ g\mid a}\tau(a)\ll (A/g)\tau(g)L\)
and \(1/\varphi(d)\ll L/d\), summing over \(g\) and the
\(O(L^2)\) dyad pairs proves the first part of (6).

For the error integral put
\[
       Y=N\eta/s^2,\qquad T=1+Y,\qquad w(t)=(1+|t|/T)^{-20}.
\]
For any input \(B_0(t)\) supported on \(|t|\le n^{12}\),
\[
 \int_{|\lambda|\le Y}\left|\int G(t,\lambda)B_0(t)\,dt\right|^2d\lambda
           \ll \min(1,Y)\int w(t)|B_0(t)|^2dt.                  \tag{9}
\]
For \(Y<1\) use rapid decay of \(G\) and Cauchy. Otherwise
on \(|t|\le C T\) use Plancherel in \(\lambda\) extended to
the line, changing variables to \(x=e^u\) on the fixed compact
support, and then Plancherel in \(u\). For \(|t|>CT\) with
sufficiently large fixed \(C\), the kernel is \(O(|t|^{-20})\)
by nonstationary phase, so Cauchy with \(w\) suffices even over
the whole interval of length \(2Y\).

With \(Z=A/g\) the single-modulus hybrid mean estimate is
\[
   \sum_{\chi\bmod d}\int w(t)|A_\chi(t)|^2dt
            \ll (Z+dT) Z\tau(g)^2 L^3 .                         \tag{10}
\]
For a time integral up to height \(T\), Plancherel with a box
of width \(1/T\) bounds it by \(O(T^2)\) times the integral
in \(y\) of the square of the sum restricted to
\(y<\log(a/g)\le y+1/T\). This uses the lower bound
\(\gg1/T\) on the box transform in angular units. Apply
orthogonality and Cauchy on residue classes at cost
\(O(Z/T+d)\) times the coefficient square sum; each term
occurs over length \(1/T\). That square sum on the entire dyad
is \(\ll Z\tau(g)^2 L^3\) by the usual second moment of
\(\tau\). Summing over dyadic multiples of \(T\) gives (10).

Now apply (7), (9) and (10) with \(B_0=A_\chi\) times the
error in (5). The squared energy on this group, including
the Jacobian \(1/N\) and the squared \(O(L)\) Fourier cost,
is at most a constant times
\[
 \begin{split}
 L^2 {s\over\varphi(d)} {X L^8\over N}
        \min(1,Y)(Z+dT)Z \tau(g)^2 L^3
    &\ll L^{14}\tau(g)^2(A+sT)\min(1,Y)\\
    &\ll L^{14}\tau(g)^2 n\eta/s .
 \end{split}                                                     \tag{11}
\]
Indeed \(sT\min(1,Y)\le2sY\) and
\(A\min(1,Y)\le A\sqrt{Y}\le n\eta/s\) since \(A\le Q\)
and \(Q\le\sqrt{n\eta}\). All ignored tails are smaller than
\(n^{-50}\) after summation, by the arbitrarily high decay
above. Cauchy over \(g\mid s\) and over the dyad pairs gives
a total per \(s\) of \(O(L^{18}\tau(s)^4 n\eta/s)\), aside
from the removed prime powers. Finally
\[
              \sum_{s\le n}\tau(s)^4/s\ll L^{16}
\]
by the Euler product (the prime term is \(16/p\) and higher
terms are \(O(1/p^2)\)). This proves (6).

## 4. Assigning overlaps and retaining the numerator phase

Use a second wave \(S'\) with independent choices.
By (6) the sum over all \(s,r\) of the integrals of \(|M_s|^2\)
on the arcs is
\(O(nL^{24})\): at each center extend \(\beta\) to all reals,
obtaining \(O(L^8\tau(s)^4 n/s^2)\). Thus on any selected
subsets of the arcs the total change on replacing the product
by \(M_sM'_s\), with the target phase retained, is
\[
                            O(n\sqrt\eta\, L^{36}) .              \tag{12}
\]
This follows by Cauchy, also with multiplicity. It is important
that the sum over numerators has not yet been replaced by a
Ramanujan sum on arbitrarily restricted subsets.

Consider any union of sets \(r/s+I_s\), where
\(I_s\subset[-\eta/s^2,\eta/s^2]\) is measurable, identical for
all reduced numerators at that denominator, and may be empty.
On each point of the union assign the **least** denominator
covering it. Arcs at equal denominators are disjoint. For
\(t<s\), an intersection between two of the original full
neighborhoods implies
\[
           0<|rt-r's\bmod st|\le 2\eta s/t ,
\]
where the absolute value uses a least absolute residue.
The map \((r\bmod s,r'\bmod t)\mapsto rt-r's\bmod st\)
has image the multiples of \((s,t)\), each with \((s,t)\)
preimages. The zero class is impossible for distinct reduced
fractions, even at the wrap of the circle. Hence the number of
pairs is \(O(\eta s/t)\), **with no extra one**. Summing over
\(t<s\) bounds the number of potentially trimmed numerators
at this \(s\) by \(O(\eta s L)\).

For the product of the two main terms restore the trimmed
pieces by absolute values. Their cost, summed over \(s\), is
\[
       \ll \sum_{s\le n}(\eta s L)
               L^8\tau(s)^4 n/s^2\ll n\eta L^{25}.
\]
We can now sum all reduced numerators with the full target
phase. Consequently for any such union \(\mathcal E\)
\[
 \int_{\mathcal E} S S' e(-n\theta)d\theta
     =\sum_{s\le n} c_s(n)
        \int_{I_s}M_s(\beta)M'_s(\beta)e(-n\beta)d\beta
                          +O(n\sqrt\eta\,L^{36}).                \tag{13}
\]
This formula is uniform even when the radial sets are chosen
after seeing the coefficients, provided they do not depend on
the numerator. We make no assertion for arbitrary numerator
selection.

If \(\mathcal E\) contains \(W\) by including
\([-H/(sn),H/(sn)]\) in each \(I_s\) for \(s\le Q\), apply
(13) to \(\mathcal E\) and to \(W\) **separately**. This
avoids any ambiguity from a larger denominator in \(W\)
overlapping a smaller one in the union. For the difference,
the residual main terms cost at most
\[
 \begin{split}
  &\ll n L^8\left(
       \sum_{s\le Q}{(s,n)\tau(s)^4\over sH}
       +\sum_{Q<s\le n}{(s,n)\tau(s)^4\over s^2}\right)
                         \le n^{2/3+o(1)}.                      \tag{14}
 \end{split}
\]
Here \(|c_s(n)|\le(s,n)\), the first sum uses the integral
tail at \(n|\beta|>H/s\), and
\(\sum_{s\le n}(s,n)/s\ll\tau(n)L\) by extracting divisors.
This proves (3) for the two von Mangoldt waves without gates.

## 5. The moving bilateral Vaughan weight

Take \(B_*=n^{1/2+1/512}\),
\(\eta_*=n^{-1/512}\), and \(W_*=W(P,B_*)\). For large \(n\),
\[
          W\subset W_*\subset\mathcal G_{\eta_*}
                       \subset\mathcal G_\Delta ,
            \qquad PB_*/n\le\eta_*.
\]
The first two rectangular systems are disjoint internally.
Write \(S^V,S^\Lambda\) for the respective sums of (1) with
coefficients \(u_a\). We shall compare them first on
\(W_*\setminus W\), then outside \(W_*\). The estimates below
use \(n^{o(1)}\) factors only when there is an extra fixed
power margin available.

By \(\mu*{\bf1}={\bf1}_{l=1}\) and \(\Lambda*{\bf1}=\log\),
the exact identity at each label is
\[
 V(a,\cdot)=\Lambda-\Lambda_{\le d_a}
             -\mu_{\le d_a}*\log
             +\mu_{\le d_a}*\Lambda_{\le d_a}*{\bf1}.            \tag{15}
\]
In the last two terms first omit the lower restriction
\(l>U\), at total pointwise cost \(O(n^{127/256+o(1)})\),
since the corrected product is \(\le Q U<P\) for large \(n\)
and product coefficients are divisor bounded. The term
\(\Lambda_{\le d_a}\) also has product \(\le P\). The remaining
difference is a sum of two expressions
\[
   \sum_{f\le P}\xi_f\sum_{z\le n/f} b(z)e(fz\theta),\quad
      |\xi_f|\le n^{o(1)},\qquad b(z)=1\ \text{or}\ \log z.     \tag{16}
\]
Indeed \(f=ai\) or \(aij\), with \(i,j\le d_a\);
the coefficient collects just the allowed factorizations.
In particular \(aij\le P\) and the original moving cutoffs
do not depend on the free variable \(z\). Parseval for
each original wave gives squared norm \(\le n^{1+o(1)}\)
by the same divisor bound.

Outside \(W_*\) the points \(f\theta,\ 0\le f\le P\), are
separated modulo one by more than \(B_*/n\); otherwise
reduce the approximating fraction for their difference.
Thus \(\sum_{1\le f\le P}\|f\theta\|^{-1}\ll(n/B_*)L\).
By the geometric sum and partial summation the difference
of the two waves there is
\(O(n^{1/2-1/512+o(1)})\). On **any** subset of that complement,
substitution in the integral of the product therefore costs
\[
                           O(n^{1-1/512+o(1)})                  \tag{17}
\]
by Cauchy and Parseval.

Inside \(W_*\), at a reduced \(r/s+\beta\), the \(s\mid f\)
part of (16) is independent of \(r\), and bounded by
\[
        n^{o(1)}\sum_{\substack{f\le P\\s\mid f}}
              {n\over f(1+n|\beta|)}
                          \ll {n^{1+o(1)}\over s(1+n|\beta|)}.  \tag{18}
\]
Indeed \(f|\beta|\le\eta_*/s\), so partial summation gives
the stated bound also at \(\beta=0\). For \(s\nmid f\) we have
\(\|fr/s+f\beta\|\ge (1-\eta_*)\|fr/s\|\).
The nonmultiples cost \(O((P+s)n^{o(1)})\) pointwise, by
summing reciprocals in complete residue blocks, hence
\(O(n^{127/256+o(1)})\). Use (18) as the addition to the
main term \(M_s\), and all other differences as errors.
On \(W_*\) the squared norms of both main terms are
\(\le n^{1+o(1)}\), while the errors have squared norm
\(\le n^{1-1/512+o(1)}\) by (6) at \(\eta_*\) and the last
pointwise bound. Thus on \(W_*\setminus W\) the product
replacement costs \(O(n^{1-1/1024+o(1)})\). There is no
overlap to trim here. The full numerator sums give (14)
up to subpower factors, with (18) in place of either main term
if needed. In particular the signed integral over
\(W_*\setminus W\) for **any** choices of the two weights is
\(O(n^{1-1/1024+o(1)})\).

It follows from this estimate and (17) that on
\(\mathcal G_\Delta\setminus W\) either Vaughan wave can be
changed to its von Mangoldt counterpart at total cost
\(O(n^{1-1/1024+o(1)})=O(n\sqrt\Delta)\). Use the result of
Section 4 on the latter product. This proves (3) before gates.

## 6. Gates, rectangular arcs and the ordinary weight

To restore a comparison, rank the two lists on a common scale,
ordering ties as needed. Separate the first differing binary
digit, with prescribed bits in the correct order. Require
equality of the preceding prefixes by taking the expectation of
the product of two entries of the **same** list of independent fair signs
indexed by prefix. After fixing these signs they are just
one-label multipliers of modulus at most one. Thus each comparison
costs \(O(L)\), and the iterations are harmless for fixed \(j\).
This proves (3).

For Corollary 2 first take both von Mangoldt waves. Use
\(\eta=\max(n^{-1/1024},K^2/n)\) in (13), applying it to
\(W(K,K)\) and \(W\) separately, then (14). This gives the
required fixed power. In Section 5 now change only the auxiliary
width to
\[
   B_*=n^{1/2+b},\qquad
       b=\min(1/512,(1/2-\kappa)/2)>0 .
\]
The progression estimates remain valid, with \(1/512\)
replaced by \(b\) in (17). The two systems \(W_*\) and
\(W(K,K)\) lie inside \(W(\max(P,K),B_*)\), whose arcs are
disjoint because \(\max(P,K)B_*=o(n)\). Their intersection
therefore consists of complete numerator lists with the
lesser widths, and contains \(W\) in the same sense. On this
intersection minus \(W\) we may apply (18), (6) with
\(\eta_*=n^{-1/512}\), and the same tail calculation (14).
Off \(W_*\) use (17). This proves the claim, including
comparisons by the same binary argument.

For Corollary 3 take \(u_1=1\), all other weights zero,
\(J=[1,n]\) in Section 3. Summing (8) over the dyads gives
\[
        M_s(\beta)={\mu(s)\over\varphi(s)}
                  \left(\int_0^n e(\beta x)\,dx+O(1)\right).
\]
Indeed the real dyadic pieces meet at their half-integer ends,
and the smoothed product cutoff changes the endpoints by
bounded total length. The \(O(1)\) in parentheses can be
removed in the integrated product at cost \(O(\sqrt n L^{12})\)
by Cauchy: its squared norm including the prefactor, on the
lists of intervals, is \(O(1)\) by convergence of
\(\sum_s1/(s^2\varphi(s))\). Now use (13). On the full real
line the integral of the squared continuous wave against
\(e(-n\beta)\) is \(n\), by Fourier inversion of the triangular
convolution. Set \(Y_0=\sqrt{n\Delta}\). Extending the intervals
and the series costs at most a constant times
\[
   \sum_{s\le Y_0}{(s,n)\over\varphi(s)^2}{s^2\over\Delta}
      + n \sum_{s>Y_0}{(s,n)\over\varphi(s)^2}
                         \ll \tau(n)L^2\sqrt{n/\Delta}.           \tag{19}
\]
Use \(\sum_{s\le Z}(s,n)\le Z\tau(n)\) and dyadic summation
with \(s/\varphi(s)\ll1+\log s\). This proves (4).

Finally
\[
                |\mathcal G_\Delta|\ll \Delta L ,
\]
by adding lengths. For inverse-logarithmic choices of sufficiently
high degree the surviving set actually has measure tending to
one. What has been localized is an arithmetic obstruction, not
a fixed percentage of the problem. If \(p_i/q_i\) is a continued
fraction convergent of a surviving angle with \(q_i\le n\), the
next partial quotient, when present, is \(<1/\Delta\) by the
usual upper bound on the approximation error. Nothing here
controls the total cancellation among all such angles.

## 7. Provenance and scope

* [D] OpenAI, *The extended Riemann hypothesis for Dedekind zeta
  functions*, family 384, at commit
  0a7d702ba75db81ba09de7600adeefcd637588c1. The input is the
  primitive Dirichlet declaration in the namespace
  `OAI.NumberTheory.GRH`, theorem
  `generalized_riemann_hypothesis`, in the module
  `ExtendedRiemannHypothesis.FormalConjectures` under the
  number-theory directory. See Andrew Sutherland's public
  independent checks of this commit, December 2026. We rely
  on the external result; we did not rebuild it. This application
  is a paper proof, not part of that formalization.
* J. Liu, M.-C. Liu and T. Wang, *On the almost Goldbach problem
  of Linnik*, J. Théor. Nombres Bordeaux 11 (1999), 133–147,
  Theorem 2, Lemma 1 and (2.7), under GRH. They give a classical
  nearly square-root rectangular major-arc result and the relevant
  single-character local bound; their Lemma 1 already gives the
  basic unweighted short-arc estimate with \(Q_{\rm there}=s/\Delta\)
  in its range. The ordinary-weight corollary is included for
  orientation, not claimed as a new local prime estimate.
* T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, *A mean-square
  estimate for the binary Goldbach problem under Dirichlet GRH*,
  Hexagon 2612.01454v1, December 2026. See also the local
  numerator calculation for B22 in the earlier project draft
  *The moving B22 mean square with a critical-line input*,
  Note 30, Section 3. We use a one-sided variant with arbitrary
  divisor-bounded short coefficients, retaining explicit logarithmic
  losses and handling very short arcs as well.
* Notes 61 and 62 of this series for the actual amplitude tests,
  comparison device, and the previous signed annulus without
  [D]. The new calculation treats all denominator scales in one
  union, controls the cross-scale trimming loss, and preserves
  both moving cutoffs.

No resolution of B22 or of the binary Goldbach conjecture
is asserted.

# An exact certificate for all sufficiently large even orders of the box problem

Private AI-assisted research note, 15 December 2026. Computer-assisted integer-polynomial proof; not a Lean formalization or peer review. This is a separate extension of the previously frozen lower bounds and does not alter that manuscript.

## 1. Assertion and scope

Put \(g_X=1-X^2,\ g_Y=1-Y^2\). Write \(e_N\) for the infimum of the shifts \(a\ge0\) for which \(g_Xg_Y+a=\sigma_0+g_X\sigma_X+g_Y\sigma_Y\), the \(\sigma\)'s real sums of polynomial squares, every **whole term** of degree at most \(2N\). Here and below \(N\) is the hierarchy order. There is **no** multiplier \(g_Xg_Y\). With \(\lambda=1+\sqrt2,\ s=k\lambda-1\), we obtain

\[
    e_{2k}=\frac1{4s^2(s^2-1)}
    \qquad\text{for every sufficiently large integer } k .
\]

The finite-order expression itself was suggested by [Baldi–Kočvara, §3.2, Problem 6, (10)](https://arxiv.org/html/2612.07255v1#S3.SS2), in the opposite sign convention for the optimization value. Their numerical discussion distinguishes orders 4 and 6. No particular starting order, odd-order upper bound, or assertion for Problem 5 is needed here. The lower bound is the previously frozen even-order Hermite comparison (SHA-256 b4c9af0feee10af31d84ec814df4a2e597630e77c64560284c7a946d0bf24418), which holds for every \(k\ge2\). We prove the upper bound without using any asymptotic approximation theorem.

## 2. A finite trigonometric lift

Let \(D(z)=1-z^2,\ t=z-w\). We need a polynomial identity
\[
  1+s^2(s^2-1)t^2
  =\|A(z,w)\|^2+D(z)D(w)\|V(z,w)\|^2
   +D(z)\|B(z,w)\|^2+D(w)\|B(w,z)\|^2 .                         \tag{1}
\]
The vector entries of \(A,V\) are symmetric of bidegrees at most \((k,k)\), \((k-1,k-1)\), respectively. Those of \(B\) have bidegree at most \((k-1,k)\), without a symmetry requirement.

Indeed put \(X=\cos\theta,\ Y=\cos\phi,\ z=\cos(\theta+\phi),\ w=\cos(\theta-\phi)\). The left side of (1) is \(1+4s^2(s^2-1)g_Xg_Y\). Use the rows \(A\) and \(\sin(\theta+\phi)\sin(\theta-\phi)V\) directly; each is even separately in the two angles. For the other two families take the sum and difference of \(\sin(\theta+\phi)B(z,w)\) and \(\sin(\theta-\phi)B(w,z)\), divided by \(\sqrt2\). Each resulting row is odd in one angle only. All rows have frequencies \((a+b,a-b)\) with \(|a|,|b|\le k\), so total frequency at most \(2k\). Expanding in cosines and sines gives ordinary polynomial rows of total degree at most \(2k\), or a single \(\sin\theta\) or \(\sin\phi\) times such a polynomial of degree at most \(2k-1\). After division by \(4s^2(s^2-1)\), (1) gives the claim at order \(2k\).

## 3. Exact discrete tail factors

For integers \(\ell=k,k-1\), assume \(k\ge7\) for this construction. Let \(T_j,U_j\) be the usual Chebyshev polynomials of the first and second kind, respectively. Write \(H=U_{\ell-1}/\ell\), \(d_i=(\ell^2-i^2)^{1/2}\), and, on \(-1<z<1\),
\[
  j_m=D^{m/2}H^{(m)}/\prod_{i=1}^m d_i\quad (0\le m<\ell).
\]
Thus the even \(j_m\)'s are polynomials of degree at most \(\ell-1\), and the odd \(j_m\)'s are \(\sqrt D\) times polynomials of degree at most \(\ell-2\). We need
\[
 \sum_m(2m+1)j_m^2=1,\qquad
 \sum_m(-1)^m(2m+1)j_m^2=T_\ell H/z .                       \tag{2}
\]
The apparent singularity is removable. In fact \(DH''-3zH'+(\ell^2-1)H=0\), hence
\(DH^{(m+1)}=(2m+1)zH^{(m)}-d_m^2 H^{(m-1)}\) for \(m\ge1\). With \(z=\cos\theta\) and the signed sine in place of \(\sqrt D\), this gives
\[
 (2m+1)\partial_\theta j_m=m d_m j_{m-1}-(m+1)d_{m+1}j_{m+1}
\]
with absent terms omitted at both ends. Therefore \((\sqrt{2m+1}\,j_m)_m\) is the orbit of the first coordinate vector under a one-parameter orthogonal group. Its norm and its inner product at \(\theta,-\theta\) give (2), since \(H(\cos 2\theta)=T_\ell(z)H(z)/z\).

Define
\[
 M_\ell=(1+T_\ell H/z)/2-H^2-5j_2^2-9j_4^2,\qquad
 N_\ell=(1-T_\ell H/z)/2-3j_1^2-7j_3^2 .
\]
By (2), these are, respectively, a sum of squares of polynomial rows of degree \(\le\ell-1\) and \(D\) times a sum of squares of degree-\(\le\ell-2\) rows. The same descriptions hold for \(J_{4,\ell}\) and \(J_{5,\ell}\), respectively, where \(J_{m,\ell}=1-\sum_{i<m}(2i+1)j_i^2\). To check the latter assertion, (2) gives divisibility by \(D^m\) and the recurrence gives
\[
 J'_{m,\ell}=-2m d_m j_m j_{m-1}/\sqrt D
          =m(j_m^2)'-2m(m+1)zj_m^2/D .
\]
These are polynomial identities. Integrate from \(z\) to 1: \(J_{m,\ell}=m j_m(z)^2+2m(m+1)\int_z^1 u j_m(u)^2/D(u)\,du\). For \(z>1\) both terms have sign \((-1)^m\) or vanish; for \(0\le z\le1\) use (2). By evenness and continuity \(J_{m,\ell}/D^m\ge0\) on all of \(\mathbb R\). A nonnegative univariate real polynomial is a sum of squares of rows of at most half its degree. Restoring the powers of \(D\) proves the assertion.

## 4. The fixed-size identity system

Here is a specification of the exact coefficient array in the accompanying checker. All indices in its lists begin at 0. Write \(h=1/k\), \(T=T_k(z),\ S=U_{k-1}(z)\). Use the same letters with an argument \(w\) for the other variable. The notation \(\widehat f\) for a univariate expression denotes \((-1)^k f(-z)\). We construct (1) multiplied by \(c^2h^4\), where
\[
 j_+=1-2h+3(\sqrt2-1)h^2,\quad j_-=1-2h,\quad c=4(1-h)j_+j_- .
\]
All row lists below generate quadratic forms in free real positive definite Gram matrices. We seek **one** solution, not a parameterization of the full cone.

Set \(R=T-zS=-U_{k-2}\), \(F=(T-hS)/(z-1)-S\),
\[
 P=(\lambda^2-\lambda h)R+\lambda^2F,\qquad
 Q=-2(\lambda^2-\lambda h)R-(2+\sqrt2)hF,
 \qquad L=\tfrac h{2(1-h)}((1-h)S+zS-T).
\]
The quotient is polynomial since \(T(1)-hS(1)=0\), and \(F=[R+(1-h)S]/(z-1)\). Thus \(P,Q\) have degree at most \(k-2\) and \(L\) at most \(k-1\). For two univariate expressions use \(f\otimes g=f(z)g(w)\). The distinguished rows of the first two lists are
\[
\begin{split}
 a&=ch^2[T\otimes T-(1-zw)S\otimes S]\\
 &\quad+3h^2(\sqrt2-1)^2 t^2
     [j_-(P+\widehat P)^{\otimes2}+j_+(P-\widehat P)^{\otimes2}],\\
 b&=ch^2(S\otimes T+T\otimes S-t S\otimes S)/\sqrt2
      -ct(Q\otimes L+\widehat Q\otimes\widehat L)/2 .
\end{split}                                                     \tag{3}
\]
They have precisely the allowed upper degree bounds (in \(b\) combine \(T-zS\)); \(a\) is symmetric. The choice of (3) was motivated by matching the extremal one-variable comparison on the boundary. Only the displayed formulas and the checked identity are used.

For \(i=0,1\), set \(\ell=k-i,\ q_i=1-ih,\ f_{mi}=q_i^2-m^2h^2,\ C_{mi}=q_i^2\prod_{j=1}^m f_{ji}\). In each group of three use the \(j_m\)'s of this \(\ell\). Concatenate in order \(i=0,1\) the lists
\[
 E_i=(q_i(T_{\ell-1}-H),\sqrt{C_{2i}}j_2,\sqrt{C_{4i}}j_4),\quad
 O_i=(U_{\ell-2},\sqrt{C_{1i}}j_1/\sqrt D,\sqrt{C_{3i}}j_3/\sqrt D).
\]
Here subscripts on \(C_{mi}\) denote the pair \((m,i)\). Denote the concatenated lists by \(E,O\), each entry retaining tag \(i\). Define
\[
 U_0^*=2C_{40}C_{41}(M_k+(1-h)M_{k-1}),\quad U_1^*=C_{30}J_{4,k},
 \qquad W_0^*=2C_{30}C_{31}(N_k+(1-h)N_{k-1}),\quad W_1^*=C_{40}J_{5,k}.
\]
The stars distinguish the \(U_i^*\)'s from Chebyshev polynomials. The \(U_i^*\)'s are unweighted sums of squares; the \(W_i^*\)'s carry one \(D\), with degree budgets as in §3.

For a list \(Z\), let \(\wedge_p Z\) be the entries \(t(Z_i\otimes Z_j-Z_j\otimes Z_i)\) in lexicographic order of \(i>j\) with tag xor \(p\). Let \(R_p\) be the list of \(t O_i\otimes E_j\) in lexicographic order with tag xor \(p\). Let \(\mathcal S\) denote **sum** with the swap \(z\leftrightarrow w\), and \(G(Z)\) a new Gram form in list \(Z\). The following are the blocks, with independent Gram variables for each:

* A: \(G([a]+\wedge_1 E)\), deleting the last entry of the list. B: \(\mathcal S[D(z)G([b]+R_1)]\), first replacing entry 1 by entry 1 minus \((1-h)\) times entry 10, then deleting entry 10.
* Ao: \(G(\wedge_0 E)\). Bo: \(\mathcal S[D(z)G(R_0)]\), deleting the original entries 0 and 9.
* V0,V1: \(D(z)D(w)G(\wedge_p O)\), \(p=0,1\).
* For \(i=0,1\) and each \(p=0,1\), U\(ip\): \(\mathcal S[t^2U_i^*(z)D(w)G(O_p(w))]\), W\(ip\): \(\mathcal S[t^2 W_i^*(z)G(E_p(w))]\). Then for \(j=0,1\) except \((i,j)=(0,0)\), C\(ij\): \(\mathcal S[t^2 U_i^*(z)W_j^*(w)]\) times a positive scalar.

Each of the last three types is a sum of paired B-type terms by multiplying independent square rows from §3. The factor \(t\) adds at most one to each degree. All wedge rows are symmetric, so every term has the form in (1).

### Exact finite coefficient model

The polynomial identities are imposed with **more** equations than substituting the true Chebyshev functions would require. Treat \((T,S)\) as formal variables at each point. Replace the constant 1 representing a squared norm by \(T^2+DS^2\), separately in each coordinate. Work in homogeneous degree two per pair, and write \(S=1\) in the code. Thus \(T,V\) there mean the two independent remaining coordinates. For \(\ell=k-1\) the pair is \(zT+DS,zS-T\); this preserves \(T^2+DS^2\). In this convention \(\widehat P,\widehat Q\) are obtained by negating the expression at \((-z,-T,S)\), likewise for \(L\). To remove square roots use
\[
 R_0'=S_\ell,\quad R_1'=zh S_\ell-q_i T_\ell,\qquad
 R_{m+1}'=(2m+1)hz R_m'- f_{mi}D R_{m-1}',\quad
 j_m=\frac{h R_m'}{\sqrt{C_{mi}} D^{m/2}},
\]
where \(S_\ell=U_{\ell-1}\); the last equality follows from the recurrence of §3. The two \(1/z\) terms in either combined tail cancel by
\((T S+T_{k-1}U_{k-2})/z=2zTS+DS^2-T^2\).
Clear denominators by multiplying the whole identity by \(D(z)^4D(w)^4\). Thus every coefficient is in \(\mathbb Z[\sqrt2][h]\). Equality of these homogeneous polynomials implies the desired ordinary identity, including all exceptional points by polynomial continuation.

Use the 490 lower-triangular entries of the 17 Gram blocks in the stated order (row by row; off-diagonal coefficients doubled), and one scalar multiplying the target with sign **negative**. Two additional equations say the two distinguished Gram diagonal entries are the negative of this scalar. The coefficient matrix \(A(h)\) has size \(582\times491\): 580 representative coefficient rows using symmetry, and the two extra rows. Its degree in \(h\) is at most 29.

## 5. Exact saturation and opening the cone

Here is the finite check that replaces a numerical limiting argument. For a polynomial matrix over \(\mathbb Q(\sqrt2)\), do the following row operations, called compression in the code.

1. Delete zero rows; remove common powers of the parameter and nonzero integer contents from individual rows.
2. At parameter zero choose independent rows and eliminate the constant term of every other row using them. Repeat until the constant terms of all surviving rows are independent.

Every step is equivalent at every nonzero parameter, not merely asymptotically. In the implementation a prime is used to **choose** the pivot rows and columns. Independence follows by reduction, and every cancellation is made over the exact number field, including an assertion checking all constant terms. A pair \(a+b\sqrt2\) is represented by two integers after clearing denominators. Integer matrix products use unbounded integers or an explicit safe bit bound for the signed 64-bit path. The first compression terminates after 24 eliminations, with exactly 94 rows.

We next change the row lists, i.e. apply congruences to the unknown matrices in the coefficient system. For \(h>0\) all are invertible.
 
* Multiply entries A[1], B[1], V1[0] and entry 0 of each of the eight U/W blocks by \(h\); compress.
* In B and Bo use the four pivot-vector pairs specified by `changes` in the code. Within each block, for each pair \((p,X)\), replace each nonpivot profile \(f_i\) by \(f_i-X_i f_p\) (sum the corrections for multiple pairs). The pivot profiles are unchanged, and the coefficient vectors restrict to the identity on the pivots.
* Set \(h=u^2\), multiply those four pivot profiles by \(u\), then compress at \(u=0\).

The half-power is useful: it keeps the four directions that disappear under unscaled specialization, without suppressing their first-order squared contributions. For every \(u>0\) the final matrix \(H(u)\) describes an equivalent homogeneous Gram problem. At \(u=0\), it still has 94 independent rows. For clarity, congruence on lower-triangular coefficients includes the ratio of the new and old multiplicities (one on the diagonal, two otherwise).

The accompanying integer data contain a length-491 seed \(x\) and a set of 94 pivot columns \(I\). Set \(P=H(0)_{:,I}\). The exact checker verifies invertibility and projects the seed onto the kernel by
\[
       x_*=x-\iota_I P^{-1}H(0)x .
\]
Here \(\iota_I\) inserts the correction in columns \(I\). It verifies \(H(0)x_*=0\), a strictly negative last component, and all **91 leading principal determinants** of the 17 Gram blocks strictly positive by Sylvester's criterion. The latter uses exact fraction-free elimination in \(\mathbb Z[\sqrt2]\) after clearing a common positive denominator. No floating-point feasibility assertion is used.

Now replace \(H(0)\) by \(H(u)\) in that projection, keeping \(x,I\) fixed. The pivot remains invertible on a neighborhood of zero. All blocks remain positive definite and the last coordinate remains strictly negative by continuity. Divide by its negative to normalize the right side. Undo the congruences, substitute \(u=1/\sqrt k\), and use (1). This proves the asserted finite equality for all sufficiently large \(k\), without identifying the first valid \(k\).

## 6. Reproduction and scope of the check

Use Python 3, NumPy and python-flint, and run `python3 -B check.py` without optimization flags. The exact checker constructs the polynomial matrix, performs the compressions and congruences, and checks the projected seed. The angle lift, tail identities and continuity argument are analytic parts of the proof, not machine-formalized. The numerical SDP used for discovery is unnecessary for verification. The files are for private review; there is no claim of peer review or priority clearance.

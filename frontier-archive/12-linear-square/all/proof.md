# Exact certificates at every order of the linear square example

Private AI-assisted research note, 15 December 2026. This is a computer-assisted proof, not Lean or peer review. The formula is [Baldi–Kočvara, arXiv:2612.07255v1, §3.2, Problem 5, equation (9)](https://arxiv.org/html/2612.07255v1#S3.SS2), conjectured from high-precision values (Table 6). Problem 6 and the previous odd-order proof are distinguished below. Earlier asymptotic work includes [Baldi–Slot](https://arxiv.org/abs/2302.12558v3) and [Taveira Blomenhofer et al.](https://arxiv.org/abs/2610.24638v1). Targeted searches do not establish global priority.

## 1. The theorem

Let \(g_N\) be the infimum of nonnegative \(a\) for which
\[
 (1-X)(1-Y)+a=\sigma_0+(1-X)\sigma_1+(1+X)\sigma_2+(1-Y)\sigma_3+(1+Y)\sigma_4
\]
with sums of real polynomial squares \(\sigma_i\), each **whole term** of degree at most \(2N\). No products of the generators are allowed. Set \(\lambda=1+\sqrt2\), \(\beta=\sqrt2-1\). For every positive integer \(k\),
\[
 \boxed{g_{k+1}=a_k:=\frac1{s^2(s^2-1)}
      =\frac{\beta^4}{k^2(k^2-\beta^2)},\qquad s=\lambda k.}
\]
The infimum is attained. The sign is opposite to the relaxation value in the cited paper. At order 1 no shift works: the quadratic homogeneous part would have to be a sum of squares, but \(XY\) is indefinite.

Write \(e_N\) for the corresponding error for \((1-X^2)(1-Y^2)\) with \(1-X^2,1-Y^2\) in the same degree convention. We also recover \(e_{2k+1}=g_{k+1}/4\) by substituting \(2X^2-1,2Y^2-1\) in the linear certificate and dividing by four. Indeed every certificate we construct uses only the linear generators with square factors of degree at most \(k\). Substitution gives either unweighted squares or single quadratic generators with whole degree at most \(4k+2\). The two matching lower bounds, for all \(k\ge1\), are proved in the included `base/lower.tex` by polynomial interpolation. This argument does not use the lower bound for even orders in the quadratic problem.

We use the previously verified direct construction for \(k\le10\). For \(k\ge11\), the previous half-frequency construction for odd quadratic orders is not, as stated, a certificate for linear orders: one symmetry sector and the unrestricted tail parities are unavailable. A parity-preserving transfer and a sign argument on the imaginary axis repair precisely that obstruction. The previous A and B templates, as well as the common lower and tail identities, are included for reproducibility. The two new upper systems are split by \(k\bmod 2\).

## 2. Direct certificates for the first ten values

Write \(x=1-X,\ y=1-Y,\ T=T_k(1-x),\ S=U_{k-1}(1-x)\). Let \(b=1+2s,\ m=s(s+1)\) and set
\[
\begin{aligned}
 Q&=(1-mx)T+x(b-mx)S,& H&=-(2-x)(1-mx)S+(b-mx)T,\\
 p_0&=T+\sqrt2(2-x)S,& q_0&=T-\sqrt2\,xS,\\
 J&=q_0+T_k(1-y)-1+y(Q-q_0-T+1)/x,&
 U&=p_0+y(H-p_0)/x.
\end{aligned}
\]
The divisions are exact: \(Q(0)=q_0(0)=T_k(1)=1\) and \(H(0)=b-2k=1+2\sqrt2 k=p_0(0)\). All displayed row polynomials have total degree at most \(k\), since the terms of degree \(k+1\) cancel in \(Q,H\). Put \(V_d=(T_i(1-x)T_j(1-y))_{i,j\ge0,\ i+j\le d}\), in lexicographic order, empty for \(d<0\). Form
\[
 A=[J,\ xy(x-y)V_{k-3}],\qquad B=[U,\ y(x-y)V_{k-2}].
\]
The checker's `normal` function uses \(z=X,w=Y\), unlike the angular variables of the base construction. The exact identity checked by the method of §3 is
\[
 \mathcal S\big[(2-x)G(A)+xG(B)\big]=4(1+xy/a_k),
\]
where \(G\) means a positive definite quadratic form on its list, with a distinct matrix for each list, and \(\mathcal S\) adds the same expression with \(x,y\) exchanged. This immediately yields \(g_{k+1}\le a_k\).

## 3. A lift using only single linear generators

For \(k\ge11\) put \(h=1/k\), \(q=(1-h)(2-h)\) and
\[
 X=\cos 2\theta,\quad Y=\cos 2\phi,\quad z=\cos(\theta+\phi),\quad w=\cos(\theta-\phi),\quad
 t=z-w,\quad D(z)=1-z^2 .
\]
In particular \(t^2=(1-X)(1-Y)\). Use \(\alpha(z)=(1+z)/2,\ \gamma(z)=(1-z)/2\). Let \(\mathcal S\) add the term with \(z,w\) exchanged and \(\mathcal R\) add the term with both signs reversed, retaining the same Gram matrices. The allowed basic expressions are
\[
 \mathcal R[(1+z)(1+w)A(z,w)^2],\qquad
 \mathcal S[(1-z)(1+w)B(z,w)^2],
\]
where every row has bidegrees at most \((k,k)\), \(A(z,w)=A(w,z)\), and \(B(z,w)=B(-w,-z)\).

Indeed put \(p=(\theta+\phi)/2,\ r=(\theta-\phi)/2\). In the A sector take the orthonormal sum and difference of
\(2\cos p\cos r\,A(z,w)\) and \(2\sin p\sin r\,A(-z,-w)\).
Both are even in each angle, with signs under individual shifts by \(\pi\) respectively \((+,-)\) and \((-,+)\). In the B sector do the same for
\(2\sin p\cos r\,B(z,w)\) and \(2\cos p\sin r\,B(w,z)\).
The sum is odd only in \(\theta\), with shift signs \((-,+)\); the difference is odd only in \(\phi\), with signs \((+,-)\). Every resulting frequency has the form \((a+b,a-b)\) with half-integers of modulus at most \(k+1/2\); total absolute frequency is at most \(2k+1\). By the elementary cosine and sine recurrences, these combinations are respectively \(\cos\phi,\cos\theta,\sin\theta,\sin\phi\) times polynomials in \(X,Y\) of total degree at most \(k\): an odd frequency \(2j+1\) divided by the corresponding first sine or cosine gives degree \(j\) in the doubled cosine. Squaring extracts exactly a single linear generator up to a positive constant. The resulting polynomial identities hold globally by equality on the square.

**Parity transfer.** For any polynomial \(H(z,w)\) of bidegrees at most \((k-1,k-2)\) satisfying \(H(-z,-w)=H(z,w)\), we may also use
\[
 \mathcal S[t^2D(w)H(z,w)^2].
\]
In fact, with \(R=H(z,w),\ S=H(w,z)\), take
\[
 A=t[(1-w)R-(1-z)S],\qquad B=t[(1-w)R+(1+z)S].
\]
They have the required symmetries and degrees. Directly,
\[
 \mathcal R[\alpha(z)\alpha(w)A^2]+\mathcal S[\gamma(z)\alpha(w)B^2]
   =t^2[D(w)R^2+D(z)S^2].
\]
The cross terms cancel. The transfer applies to a positive definite Gram form on a list with the same symmetry and degree bounds, by factoring its matrix into real square rows.

## 4. Tail polynomials with a prescribed parity

Use the notation of `base/tails.tex`: for \(i=0,1\), \(\ell=k-i\), put \(q_i=1-ih\), \(C_{m,i}=q_i^2\prod_{j=1}^m(q_i^2-j^2h^2)\), and use the lists \(E_i,O_i\) in that file. Their rows have degrees at most \(\ell-1,\ell-2\) and respective parities \(\ell-1,\ell-2\) modulo 2. Define
\[
 M(z)=2C_{4,1} z^2 M_{k-1}(z),\quad N(z)=2C_{3,1} z^2 N_{k-1}(z),\quad
 L_{m,i}(z)=C_{m-1,i} J_{m,k-i}(z).
\]
By the two discrete tail identities (2) in that file, \(M\) is a sum of squares of degree-\(\le k-1\) rows of parity \(k-1\), and \(N\) is \(D\) times a sum of squares of degree-\(\le k-2\) rows of parity \(k-2\). Indeed retain the even or odd \(j_m\) terms in the two identities and multiply the rows by \(z\).

Use \(L_{m,i}\) only for \(1\le m\le5\) and \(\ell-1-m\) even. In that case the rows can all be chosen **even** in \(z\): for even \(m\), squares of degree-\(\le\ell-1\) rows; for odd \(m\), \(D\) times squares of degree-\(\le\ell-2\) rows. To prove this write \(J_{m,\ell}/D^m=P(z^2)\), a polynomial by (2) and evenness. The argument in `base/tails.tex` gives \(P(x)\ge0\) for \(x\ge0\). For \(y\ge0\), the polynomial identity
\[
 J_{m,\ell}(z)=m j_m(z)^2+2m(m+1)\int_z^1 u\,j_m(u)^2/D(u)\,du
\]
also holds at \(z=\mathrm i y\), with the integrand a polynomial and \(j_m^2\) interpreted by its polynomial formula. The \(m\)th derivative of \(U_{\ell-1}/\ell\) is even and real at imaginary arguments, so \(j_m(\mathrm i v)^2\ge0\). The path from \(\mathrm i y\) to 0 contributes \(\int_0^y v j_m(\mathrm i v)^2/(1+v^2)\,dv\ge0\); the remaining segment to 1 also contributes nonnegatively. Thus \(P(-y^2)\ge0\). Express \(P\) as sums of univariate squares, substitute \(z^2\) and restore \(D^m\). The degree bounds follow from \(\deg J_{m,\ell}\le2(\ell-1)\).

## 5. Linear-compatible profiles

We seek the exact identity with target \(4q^2[h^4+\lambda^2(\lambda^2-h^2)t^2]\). Division by \(4q^2\lambda^2(\lambda^2-h^2)\) gives the claimed shift. Use only the first two blocks of `base/proof.md` §3, A and B, with the basic weights of §3 here. They have 22 and 26 rows. The A rows are symmetric. Every B row satisfies \(B(z,w)=B(-w,-z)\) by the definition of the checked reflection there; in particular its distinguished row has this symmetry because \(T_k\) and \(U_{k-1}\) have opposite parities. In code the cleared distinguished polynomials are also checked under the corresponding formal symmetry by `base.leadodd`. Do not use block C or any old extra blocks.

For the remaining blocks write
\[
 \begin{aligned}
 S(E)&=E_1(w)[1{:}],& B(E)&=[E_0(w),z E_1(w)[1{:}]],\\
 S(O)&=O_1(w)[1{:}],& B(O)&=[O_0(w),z O_1(w)[1{:}]] .
 \end{aligned}
\]
The slice omits entry 0; in this paragraph \(B(\cdot)\) denotes the five-entry list only. Each item below gives a pair \((V,\mathcal L)\) contributing \(\mathcal S[t^2 V G(\mathcal L)]\) with a separate matrix. Plain scalar items \(V\) mean \((V,[1])\). All unmarked weights are evaluated at \(z\); \(m\) runs through \(2,4\) and \(n\) through \(1,3,5\), in increasing order. Lists are taken in the indicated order.

* For even \(k\): first \((M D(w), S(O))\), then \((L_{m,1}D(w),B(O))\) for each \(m\). Next \((L_{n,0},S(E))\) for each \(n\), retaining **only the first** entry of \(S(E)\) at \(n=5\); then \((N,S(E))\). Finally for each \(m\), use \(L_{m,1}L_{n,0}(w)\) for each \(n\) and then \(L_{m,1}N(w)\).
* For odd \(k\): first \((L_{m,0}D(w),S(O))\) for each \(m\), then \((M D(w),S(O))\), \((N,S(E))\). Next \((L_{n,1},B(E))\) for each \(n\). Finish with \(L_{m,0}L_{n,1}(w)\) in lexicographic order, then \(M L_{n,1}(w)\) for each \(n\).

To verify that every term is allowed, strip its single \(D\) and orient this factor at \(w\) using the swap if necessary. Each product row in the remaining squares has degree at most \(k-1\) in the other variable and \(k-2\) at the \(D\) coordinate; a factor \(z\) in a five-entry list uses the one extra degree from the index \(i=1\) in \(L_{m,i}\) or \(L_{n,i}\). For \(M S(O)^2\) and \(N S(E)^2\), the two row parities match: \(k-1\equiv k-3\) and \(k-2\equiv k-2\) respectively. All stripped \(L\) rows are even; \(S(E)\) and \(B(O)\) are even under simultaneous reversal when \(k\) is even, and \(S(O)\) and \(B(E)\) are even under simultaneous reversal when \(k\) is odd. The paired scalar items use only even rows, since \(N\) occurs there only at even \(k\), \(M\) only at odd \(k\). Thus §3 applies to every block.

## 6. Exact coefficient system

The coefficient construction is that of `base/proof.md` §4 with the just-specified replacement of all blocks after B. In particular \(T_k,S=U_{k-1}\) are formal homogeneous variables per coordinate before dehomogenizing at \(S=1\); constants of degree two in each pair are promoted using \(T_k^2+D S^2=1\). Clear \(D(z)^4D(w)^4\). For \(i=0,1\) use the unnormalized \(R_j'\) from `base/tails.tex` and calculate
\[
 L_{1,i}=q_i^2-h^2U_{\ell-1}^2,\quad
 L_{j+1,i}=(q_i^2-j^2h^2)L_{j,i}-(2j+1)h^2(R_j')^2/D^j .
\]
For \(M,N\) the \(z^2\) already in their definitions clears the apparent \(1/z\). These are exactly the quantities in `profiles` with the extra \(D^4\) clearance. The factor \(\sqrt2\) is handled in its real quadratic field; no square roots of rational functions enter the system.

Collect lower triangles in row order, doubling cross coefficients, and append the target as final column. The homogeneous unknown's last coordinate is strictly negative; the first diagonal entry of each of A and B is set equal to its negative, giving two extra equations. Dividing the identity by minus that scalar then normalizes the target. In each parity the checker verifies exchange symmetry and uses one coefficient per orbit. The dimensions are
\[
\begin{array}{c|rrrrr}
 k\bmod2 & \text{blocks} &\text{sum of sizes} &\text{equations}&\text{columns }c&\text{reduced rows }r\\ \hline
 0&17&75&657&656&121\\
 1&18&80&657&671&123.
\end{array}
\]
Compression as in `base/proof.md` §5 consists of unimodular-over-the-field row combinations, removal of zero rows, and division by nonzero scalar contents and powers of the parameter. The modular choices certify nonsingular minors; each elimination checks the exact constant term cancellation. Hence it preserves the kernel at every nonzero parameter. Full compression leaves \(r\) rows, proving the rank upper bound for all \(h\ne0\). From the original system select \(r\) rows by modular evaluation at 1234 and compress those alone. Independence of these rows at each needed point, proved below, upgrades their equations to the full original system.

## 7. Finite projection through k = 63

For \(k\le10\) use §2 and coefficient comparison up to exchange, with the two normalizing constraints. For \(11\le k\le63\) use the \(r\) selected and compressed rows of §6, specialize at \(h=1/k\) and clear powers of \(k\). In both cases `seeds.json` supplies a trial integer vector \(q_0\) and columns \(I\). For the first range choose independent rows by modular elimination, and for the second use all \(r\) reduced rows. On that matrix \(Z\), the checker verifies an invertible column minor \(Z_{:,I}\) and subtracts \((Z_{:,I})^{-1}Zq_0\) at those columns. It checks both components over \(\mathbb Q(\sqrt2)\) of **every** original equation in the first range and **every** reduced equation in the second. Invertibility is certified modulo \(10^9+7\) with a square root of 2, hence also in the number field.

After clearing a common positive denominator, the last sign is checked directly. For each size-\(n\) symmetric matrix \(G=A+B\sqrt2\) with integer entries in \(A,B\), take \(t\) one more than the largest bit length of the absolute entries, \(p=2t+136\), and \(C=2^pA+\lfloor2^p\sqrt2\rfloor B\). Put \(\ell=\max(t,\text{maximum bit length of }|C_{ij}|-120)\) and \(P=\lfloor2^{-\ell}C\rfloor\) entrywise. Every entry of \(2^{p-\ell}G-P\) has absolute value less than 2, so its operator norm is at most \(2n\). Exact positive leading principal determinants of \(P-2nI_n\) imply \(G\succ0\). This is an integer lower certificate, not a floating-point eigenvalue test.

## 8. Exact interval certificates for k ≥ 64

Write \(h=u^2\), \(0<u\le1/8\), \(v=16u-1\). Use the same selected rows without specializing. Perform the three profile changes `first`, `second`, `third` in order, compressing after each, by the rule of `base/proof.md` §5: from each nonpivot row subtract the indicated linear combination of pivot rows, and multiply each pivot row by \(u\). The vectors restrict to the identity on the pivots, which is checked. These are invertible congruences for \(u>0\); they fix the final scalar. The resulting \(r\times c\) matrix \(F(u)\) has degree at most 90 and integer component magnitudes less than \(2^{56}\) over \(\mathbb Z[\sqrt2]\).

Let \(Z(v)=\mathrm{diag}(2^{e_i})F((v+1)/16)\mathrm{diag}(d_j)\). The exponents in `curve0.npz` or `curve1.npz` lie in \([-48,0]\). The factors \(1\le d_j\le144\) are products of the two positive profile scales from `scale` for each Gram entry and 1 for the last coordinate. This is a positive diagonal congruence on each block.

For a matrix Chebyshev series \(A=\sum_j A_jT_j(v)\) use \(\|A\|_\Sigma=\sum_j\|A_j\|_F\). This bounds the uniform operator norm and is submultiplicative by \(2T_iT_j=T_{i+j}+T_{|i-j|}\). Expand
\[
 u^j=2^{-5j}\left[\binom{2j}{j}+2\sum_{\ell=1}^j\binom{2j}{j+\ell}T_\ell(v)\right].
\]
These coefficients are nonnegative and sum to \(8^{-j}\). Floor \(\sqrt2\) at 208 binary places, then round each Chebyshev coefficient of \(Z\) to the nearest multiple of \(2^{-96}\), obtaining \(\widehat Z\). The error in each entry of each coefficient is at most \(144\cdot2^{56}2^{-208}(8/7)+2^{-97}<2^{-96}\). Thus
\[
 \|Z-\widehat Z\|_\Sigma\le91\sqrt{123\cdot671}\,2^{-96}<2^{-81}.
\]

For each branch the remaining arrays encode \(W\) (constant \(c\times r\), denominator \(2^{24}\)), \(B(v)\) (degree 24, \(r\times r\), denominator \(2^{30}\)), and \(x(v)\) (degree 30, length \(c\), denominator \(2^{50}\)); series use ascending Chebyshev order. Exact integer convolutions, with an extra denominator 2 per Chebyshev multiplication, verify
\[
 \|W\|_\Sigma<12,\quad\|B\|_\Sigma<2^{25},\quad\|x\|_\Sigma<2^{12},
 \qquad
 \|I-B\widehat ZW\|_\Sigma<1/4,\quad
 \|B\widehat Zx\|_\Sigma<2^{-17}.
\]
Each integer matrix's Frobenius norm is bounded above by the integer square root of its squared norm plus one. The rounding allowance therefore gives, pointwise,
\[
 \|I-BZW\|_{\mathrm{op}}<1/3,\qquad \|BZx\|_2<2^{-16}.
\]
Consequently \(BZW\) is invertible with inverse norm at most \(3/2\); \(B\) is invertible and \(Z\) has full row rank. Set
\[
 x^\sharp=x-W(BZW)^{-1}BZx .
\]
Then \(Zx^\sharp=0\) and \(\|x^\sharp-x\|_2<18\cdot2^{-16}\). Reflecting a lower triangle into its symmetric matrix increases the Frobenius norm by at most \(\sqrt2\), so each block changes by operator norm less than \(2^{-11}\), as does the last scalar in absolute value.

For \(i=0,1,2,3\), express \(x((2i-4+2t)/4)\) on \(0\le t\le1\) in the Bernstein basis of degree 30. The `controls` routine uses the Chebyshev recurrence and then the monomial-to-Bernstein coefficients \(\binom{j}{m}/\binom{30}{m}\) at index \(j\) for \(t^m\). At all \(4\cdot31\) control vectors per branch the final scalar is below \(-2^{-11}\); subtracting \(2^{-11}I\) from each Gram block leaves all leading determinants positive (9,300 and 9,920 exact tests). By convex combination the same margins hold on the full interval. Thus \(x^\sharp\) has the required signs. Full row rank upgrades the selected rows to all original constraints for each positive \(u\) here. Undoing the changes and setting \(u=1/\sqrt k\) proves the upper bound for every integer \(k\ge64\), completing the proof.

## 9. Replay and scope

Use 64-bit CPython 3.12, NumPy 2.3.5 and python-flint 0.9.0. Verify the included SHA-256 manifest and run `python -I -B -u all_linear.py` without optimization. This imports the hash-checked routines `all_odd.py` and `base/check.py` but does not run their old main programs or use an old curve file. It uses no online certificate or numerical SDP solver. The executable checks the finite algebraic assertions, not the interpretation of the identities, interpolation, trigonometric lift, univariate tail lemma, or norm arguments. Approximate optimization was used for discovery only. Earlier companion notes may state narrower results for their own systems; the scope here is exactly §1.


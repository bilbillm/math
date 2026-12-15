# Exact certificates at every odd order of the quadratic box example

Private AI-assisted research note, 15 December 2026. This is a computer-assisted proof, not a Lean formalization or journal peer review. The candidate formulas are due to [Baldi–Kočvara, arXiv:2612.07255v1, §3.2, Problems 5 and 6, equations (9) and (10)](https://arxiv.org/html/2612.07255v1#S3.SS2). Their Tables 6–7 are numerical; our proof concerns exact identities. For adjacent asymptotic work see the references in `base/proof.md`. No global priority claim is made.

## 1. The result and the split

All orders use **whole-term** degree budget \(2N\) and ordinary quadratic modules with no product generators. Let \(g_N\) be the least shift making \((1-X)(1-Y)\) a sum of squares plus separate sums of squares times \(1+X,1-X,1+Y,1-Y\); let \(e_N\) denote the analogous shift for \((1-X^2)(1-Y^2)\) with \(1-X^2,1-Y^2\). Equivalently take infima. In the equalities below the shifts are attained. These are the negatives of the corresponding relaxation values.

Set \(s=(1+\sqrt2)k\) and \(a_k=1/[s^2(s^2-1)]\). Then
\[
 \boxed{e_{2k+1}=a_k/4 \quad (k=1,2,\ldots).}
 \qquad
 \boxed{g_{k+1}=a_k \quad (1\le k\le10).}
\]
This proves the entire odd branch of (10), and a finite part of (9), **not** (9) in general. The even branch is separate work.

The included `base/lower.tex` proves both lower bounds for every \(k\ge1\) by a common interpolation inequality. This uses no even-order lower argument. For the upper bound we give direct linear-generator certificates when \(1\le k\le10\). When \(k\ge11\) we use the half-frequency construction and exact row compression of `base/proof.md` §§2–5 and `base/tails.tex` (unchanged files included here). We replace the unspecified continuity neighborhood in that proof by an exact interval argument covering \(k\ge64\), and certify \(11\le k\le63\) separately.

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
where \(G\) means a positive definite quadratic form on its list, with a distinct matrix for each list, and \(\mathcal S\) adds the same expression with \(x,y\) exchanged. This immediately yields \(g_{k+1}\le a_k\). Substitute \(X\gets2X^2-1,\ Y\gets2Y^2-1\) in the resulting certificate. Each \(x\) becomes \(2(1-X^2)\), each \(2-x\) becomes \(2X^2\), and similarly for \(y\). With total degree at most \(4k+2\), division by four gives \(e_{2k+1}\le a_k/4\).

## 3. Exact finite projection

As in the base proof, record lower triangles in row order with doubled cross coefficients, append a scalar multiplying the target, and require it to be negative. The distinguished first diagonals of A and B are fixed to its negative. Divide by minus this scalar for the normalized identity. When \(k\le10\), the equations compare coefficients in \(X,Y\) up to exchange plus the two diagonal constraints. When \(11\le k\le63\), use the base 657 equations; exact compression gives rank at most 124 at every nonzero \(h\). Take the 124-row subset reduced by `base.flat(base.choose(A))` before changing any profile, evaluate at \(h=1/k\) and clear powers of \(k\). An invertible 124-column minor at each such \(k\) proves equivalence to all original equations at that point.

In both ranges, `small.json` supplies an integer vector \(q\) and columns \(I\). For the first range choose rows by modular elimination, and for the second use all 124 reduced rows. On the resulting matrix \(Z\), the checker verifies an invertible column minor \(Z_{:,I}\) and subtracts \((Z_{:,I})^{-1}Zq\) at those columns of \(q\). It checks the two components over \(\mathbb Q(\sqrt2)\) of **every** original equation for the first range or **every** reduced equation for the second. Invertibility is certified modulo \(10^9+7\) with a square root of 2, hence also in the number field.

After clearing a common positive denominator, the last sign is checked directly. For each size-\(n\) symmetric matrix \(G=A+B\sqrt2\) with integer entries in \(A,B\), take \(t\) one more than the largest bit length of the absolute entries, \(p=2t+136\), and \(C=2^pA+\lfloor2^p\sqrt2\rfloor B\). Put \(\ell=\max(t,\text{maximum bit length of }|C_{ij}|-120)\) and \(P=\lfloor2^{-\ell}C\rfloor\) entrywise. Every entry of \(2^{p-\ell}G-P\) has absolute value less than 2, so its operator norm is at most \(2n\). Exact positive leading principal determinants of \(P-2nI_n\) imply \(G\succ0\). This is an integer lower certificate, not a floating-point eigenvalue test.

## 4. An exact interval reaching infinity

Write \(h=u^2\), where \(0<u\le1/8\), and \(v=16u-1\), so \(-1<v\le1\). Start from the same 124-row system without specializing \(h\). Perform the four invertible profile changes, compressing after each, exactly as in the base proof. Write the resulting \(124\times867\) matrix as \(F(u)\). The code verifies its degree at most 92 and integer component magnitudes less than \(2^{74}\) over \(\mathbb Z[\sqrt2]\).

Set \(Z(v)=\mathrm{diag}(2^{e_i})F((v+1)/16)\mathrm{diag}(d_j)\). Here the exponents in `curve.npz` lie in \([-48,0]\). The factors \(1\le d_j\le576\) are given by `factors`: products of two positive profile scales for each Gram entry and 1 for the last coordinate. This is a positive diagonal congruence on each block, hence preserves strict positivity in both directions. We prove full row rank and strict feasibility on the entire closed interval \([-1,1]\), including its limiting endpoint.

For a matrix Chebyshev series \(A=\sum_j A_jT_j(v)\), write \(\|A\|_\Sigma=\sum_j\|A_j\|_F\). This bounds the uniform operator norm and is submultiplicative by \(2T_iT_j=T_{i+j}+T_{|i-j|}\). Expand each monomial using
\[
 u^j=2^{-5j}\left[\binom{2j}{j}+2\sum_{\ell=1}^j\binom{2j}{j+\ell}T_\ell(v)\right].
\]
All these coefficients are nonnegative and sum to \(8^{-j}\). Floor \(\sqrt2\) at 208 binary places, then round each Chebyshev coefficient of \(Z\) to the nearest multiple of \(2^{-96}\), obtaining \(\widehat Z\). By the height bound, each entry of each coefficient changes by at most \(576\cdot2^{74}2^{-208}(8/7)+2^{-97}<2^{-96}\). Thus
\[
 \|Z-\widehat Z\|_\Sigma\le93\sqrt{124\cdot867}\,2^{-96}<2^{-81}.
\]

The remaining arrays in `curve.npz` encode \(W\) (constant \(867\times124\), denominator \(2^{24}\)), \(B(v)\) (degree 31, \(124\times124\), denominator \(2^{30}\)), and \(x(v)\) (degree 22, length 867, denominator \(2^{54}\)); series are in ascending Chebyshev order. The checker verifies
\[
 \|W\|_\Sigma<12,\quad \|B\|_\Sigma<2^{29},\quad \|x\|_\Sigma<32,
 \qquad
 \|I-B\widehat ZW\|_\Sigma<1/4,\quad
 \|B\widehat Zx\|_\Sigma<2^{-18}.
\]
Products are exact integer convolutions with an extra denominator 2 per Chebyshev multiplication; each Frobenius norm of an integer matrix is bounded above by the integer square root of its squared norm plus one. The rounding allowance therefore gives pointwise
\[
 \|I-BZW\|_{\mathrm{op}}<1/3,\qquad \|BZx\|_2<2^{-17}.
\]
Consequently \(BZW\) is invertible with inverse norm at most \(3/2\); \(B\) is invertible and \(Z\) has full row rank. Set
\[
 x^\sharp=x-W(BZW)^{-1}BZx .
\]
Then \(Zx^\sharp=0\) and \(\|x^\sharp-x\|_2<18\cdot2^{-17}\). Reflecting a lower triangle into its symmetric matrix increases the Frobenius norm by at most \(\sqrt2\), so every block changes by operator norm less than \(2^{-12}\), as does the final scalar in absolute value.

Finally expand \(x(2t-1)\) in the Bernstein basis of degree 22 on \(0\le t\le1\). The `controls` routine uses the Chebyshev recurrence followed by the monomial-to-Bernstein coefficients \(\binom{i}{m}/\binom{22}{m}\) at index \(i\) for \(t^m\). For each of the 23 vectors the last scalar is below \(-2^{-12}\), and subtracting \(2^{-12}I\) from each Gram block leaves all leading determinants positive (2,208 exact tests). By the convex combination property the same strict margins hold for \(x(v)\). Thus \(x^\sharp\) has the required signs. The full rank just proved upgrades the selected rows to the entire system for every positive \(u\) in this range. Undoing the changes and setting \(u=1/\sqrt k\) proves the upper bound for every integer \(k\ge64\).

## 5. Replay

With 64-bit CPython 3.12, NumPy 2.3.5 and python-flint 0.9.0, verify the manifest and run `python -I -B -u all_odd.py` in this directory, without optimization. The script imports the hash-checked base coefficient routines; no preliminary base run, SDP solver, downloaded certificate or floating-point tolerance is needed. It checks the stated finite algebra, not the interpolation argument, trigonometric lifts, univariate tail analysis, norm estimates or their mathematical interpretation. Numerical SDP work was used to discover seeds; only certified inequalities are used in the proof.


# The odd orders in the Baldi–Kočvara quadratic box example

Private AI-assisted research note, 15 December 2026. This is a computer-assisted proof, not a Lean formalization or journal peer review. All terminology uses [Baldi–Kočvara, arXiv:2612.07255v1, §3.2, Problem 6 (10)](https://arxiv.org/html/2612.07255v1#S3.SS2), with the sign of the relaxation value reversed. We prove the proposed expression in the range below; the expression itself is theirs. Their Table 7 reports numerical values, not the exact upper certificates supplied here. Prior degree and order results include [Baldi–Slot](https://arxiv.org/abs/2302.12558v3) and [Taveira Blomenhofer et al.](https://arxiv.org/abs/2610.24638v1). The targeted comparison does not establish global priority.

## 1. Statement

Write \(e_N\) for the infimum of \(a\ge0\) such that
\[
 (1-X^2)(1-Y^2)+a
 =\sigma_0+(1-X^2)\sigma_X+(1-Y^2)\sigma_Y
\]
with sums of real polynomial squares \(\sigma_i\), **each whole term of degree at most \(2N\)**. No product generator is allowed. Then
\[
 \boxed{e_{2k+1}=\frac{1}{4s^2(s^2-1)},\qquad s=(1+\sqrt2)k,}
\]
for all sufficiently large positive integers \(k\), and also at \(k=12,24\). This note does not specify the first order of equality or prove the conjecture for the four linear generators (Problem 5).

The lower inequality for every \(k\ge1\) is proved in the included fragment `lower.tex` from *Sharp corner constants for two sum-of-squares hierarchies on the square*, §§2–4. In its notation \(\beta=\sqrt2-1\) and \(1/[4s^2(s^2-1)]=\beta^4/[4k^2(k^2-\beta^2)]\). No argument for the **even** lower bound is needed.

## 2. A half-frequency lift

Assume \(k\ge7\) throughout the upper construction. Set \(D(z)=1-z^2,\ t=z-w,\ \lambda=1+\sqrt2,\ h=1/k,\ q=(1-h)(2-h)\), and \(z=\cos(\theta+\phi),\ w=\cos(\theta-\phi)\). Use the following Gram convention: \(G(L)\) denotes a quadratic form in a displayed list \(L\) of real polynomials, with a free symmetric positive definite matrix; a new block means a new matrix. The operator \(\mathcal S\) is sum with the swap \(z\leftrightarrow w\); \(\mathcal R\) is sum with the reflection \((z,w)\mapsto(-z,-w)\). In these sums retain the same Gram matrix.

Our target is
\[
 4q^2[h^4+\lambda^2(\lambda^2-h^2)t^2].
\]
The first three blocks are of the types
\[
 \mathcal R[(1+z)(1+w)G(A)],\qquad
 \mathcal S[(1-z)(1+w)G(B)],\qquad
 \mathcal S[(1-z)(1+w)G(C)] .
\]
All rows have bidegrees at most \((k,k)\); those in A are symmetric. Additional terms are of the type \(\mathcal S[D(z)G(L)]\) with bidegrees at most \((k-1,k)\).

To see sufficiency take \(X=\cos\theta,\ Y=\cos\phi\), \(p=(\theta+\phi)/2,\ r=(\theta-\phi)/2\). The A rows become \(2\cos p\cos r\,F(z,w)\), \(2\sin p\sin r\,F(-z,-w)\), both even separately in \(\theta,\phi\). For each B or C row, take the normalized sum and difference of \(2\sin p\cos r\,F(z,w)\) and \(2\cos p\sin r\,F(w,z)\); each is odd in exactly one angle. Every resulting frequency is \((a+b,a-b)\) with half-integers \(a,b\) of modulus at most \(k+1/2\). Its total absolute frequency is at most \(2k+1\). The additional terms use the normalized sum and difference of \(\sin(\theta+\phi)F(z,w)\) and \(\sin(\theta-\phi)F(w,z)\) with integer \(a,b\) of modulus at most \(k\), hence even smaller total frequency.

Thus ordinary cosine/sine expansions give polynomial squares of degree at most \(2(2k+1)\), or one generator times squares obeying the same whole-term degree bound. Since \(t^2=4(1-X^2)(1-Y^2)\), division by \(16q^2\lambda^2(\lambda^2-h^2)>0\) gives the required certificate. The identity on the square is a polynomial identity globally.

## 3. The exact lists

Put \(T=T_k(z), S=U_{k-1}(z)\) for the Chebyshev polynomials, \(c=\lambda(\lambda+h)\), \(f\otimes g=f(z)g(w)\), and \(\check f(z)=(-1)^{k-1}f(-z)\). Set
\[
\begin{aligned}
 F&=(T-hS)/(z-1)-S,\\
 H&=-(2+\sqrt2)hF+(\lambda h^2+\lambda^2)S-c(T-zS),\\
 d&=(2+\sqrt2)h(1-h)+\lambda h^2+\lambda^2-c(1-h).
\end{aligned}
\]
Here \(F\) is polynomial of degree at most \(k-2\), by the value at 1 and cancellation of leading coefficients, and \(H\) has degree at most \(k-1\). Define
\[
\begin{aligned}
 L&=T\otimes T-(1-zw)S\otimes S,\\
 a_0&=L-\sqrt2[(1-z)S\otimes T+(1-w)T\otimes S],\\
 b_0&=L+\sqrt2[zS\otimes T+wT\otimes S],\\
 a&=h^2[q a_0+3ct^2 F\otimes F],\\
 b&=q[h^2 b_0-ht(H\otimes S+S\otimes\check H-d S\otimes S)].
\end{aligned}
\]

Use \(E_i,O_i,U_i^*,W_i^*\) for \(i=0,1\) exactly as defined in the included `tails.tex` fragment from the consolidated even-order note. There \(E_i\) has three rows of degrees \(\le k-1\), \(O_i\) three of degrees \(\le k-2\), \(U_i^*\) is a sum of squares of rows of degrees \(\le k-1\), and \(W_i^*\) is \(D\) times a sum of squares of rows of degrees \(\le k-2\). The proof of those statements is included. Define the list
\[
 Z=[E_0,\ E_1,\ (1-z)O_0[0]]
\]
by concatenation, with **all list indices starting at zero**. For \(j=4,5\) replace \(Z_j\) by \((Z_j-Z_{j-3})/h\).

* A: begin with \(a\); append \(t(Z_i\otimes Z_j-Z_j\otimes Z_i)\) for \(i>j\) in lexicographic order.
* B: begin with \(b\); append \(t(\check Z_i\otimes Z_j+\check Z_j\otimes Z_i)\) for \(i\ge j\) in lexicographic order. Delete entries 6 and 10 simultaneously. In the reindexed list \(Y\), replace \(Y_j\) by \(Y_j-v_jY_1\) for \(j=12,17,20,23,26\), respectively, using
\[
  (-2(1-h^2),\ 2(1-h^2)(1+2h)(1+3h),\ 1,\ 2(1-h),\ 1).
\]
  Then delete entry 1.
* C: take \(t(\check Z_i\otimes Z_j-\check Z_j\otimes Z_i)\) for \(i>j\) in lexicographic order. Add entry 3 to entry 18, then remove entry 3.
* For \(i=0,1\), first for \(j=0,1\) append U\(ij\), W\(ij\) in that order; then for \(j=0,1\) append P\(ij\). Their contributions are respectively
\[
 \mathcal S[t^2 U_i^*(z)D(w)G(O_j(w))],\quad
 \mathcal S[t^2 W_i^*(z)G(E_j(w))],\quad
 \mathcal S[t^2 U_i^*(z)W_j^*(w)]\,p_{ij}
\]
with \(p_{ij}>0\) a one-by-one Gram block. These are additional terms of §2, by multiplying independent square rows and using the one extra degree for \(t\).

The 15 blocks have sizes 22,26,20, eight 3's and four 1's. We only seek one solution in this family; none of the pruning or profile choices needs to preserve every possible certificate.

## 4. Exact homogeneous system

Use the 866 lower-triangle entries in block order (row by row, cross coefficients doubled), followed by a scalar multiplying the target. The scalar must be negative; the two extra equations set each distinguished Gram diagonal entry A[0,0], B[0,0] equal to its negative. The upper bound follows by dividing the positive sums by minus that scalar.

The code builds a stronger formal identity using two independent homogeneous variables \(T,S\) at each coordinate, dehomogenizing by \(S=1\), with \(T,V\) as remaining variables. Replace a squared constant 1 by \(T^2+D S^2\) in that coordinate. Use \(T_{k-1}=zT+DS,\ U_{k-2}=zS-T\); the checked reflection \(\check f\) is substitution \((-z,-T,S)\) for \((z,T,S)\). For the starred tails the two \(1/z\) terms in a combined pair cancel by
\[
 (TS+T_{k-1}U_{k-2})/z=2zTS+DS^2-T^2.
\]
The unnormalized derivative recurrence in the accompanying fragment computes the remaining rational expressions. Multiply by \(D(z)^4D(w)^4\); all resulting coefficients belong to \(\mathbb Z[\sqrt2][h]\). In the code the univariate rows have been multiplied by \(D^2\) and the starred sums by \(D^4\). Thus the additional factor on \(a,b\) is \(D(z)^2D(w)^2\). The possible offset \(1/(z-1)\) in \(F\) is cleared using \(D/(z-1)=-(1+z)\). The formal identity gives the polynomial identity, including exceptional arguments by continuation.

The checker confirms symmetry and uses just one coefficient for each exchange orbit. The matrix has 657 rows including the two normalizations and 867 columns. First, for \(k=12,24\), solve by the seed projection below, checking **all** equations after clearing powers of \(k\). This directly proves the two individual cases.

## 5. Opening the cone at zero

For a polynomial matrix over \(\mathbb Q(\sqrt2)\) use compression: delete zero rows, divide out powers of the parameter and nonzero integer contents, select independent constant rows, eliminate constant terms from every other row, and repeat. Each step preserves the kernel at **every nonzero parameter**. The modular arithmetic in the code chooses pivots and certifies nonsingular minors; all row cancellations are performed exactly in the number field. All determinant tests are exact sign comparisons. Integer matrix products use unbounded integers or the explicit safe bit test in the code.

Full compression terminates with 124 rows, hence rank at most 124 for every nonzero \(h\). For smaller coefficients, select 124 original rows using a modular evaluation at 1234, and compress these alone. They represent a subset of the constraints; we will prove their independence at all sufficiently small positive parameters before using them for the full problem.

Write \(h=u^2\). Perform the four changes specified by `ch5`, `ch6`, `ch7`, `ch8` in the checker, in order. Each block receives a set of pairs \((p,x)\), where \(p\) is a pivot index and the vectors \(x\) restrict to the identity on that block's pivots. Within that block replace each nonpivot profile \(f_i\) by \(f_i-\sum_{(p,x)}x_i f_p\); multiply each pivot profile by \(u\). These are invertible profile changes at \(u>0\), or equivalently congruences on the corresponding Gram variables, and do not touch the last scalar. Compress in \(u\) after each of the four changes. A signed list in `rawc4` records individual \(+1\) or \(-1\) entries at the absolute indices, adding repeats, in addition to the pivot entry 1. The pair \((6,4)\) in the second change denotes \(6+4\sqrt2\).

The resulting matrix \(M(u)\) has size \(124\times867\). At \(u=0\) the supplied 124 pivot columns \(I\) give an invertible minor \(P=M(0)_{:,I}\). From the integer seed \(x\) take
\[
 x_* = x-\iota_I P^{-1}M(0)x ,
\]
where \(\iota_I\) inserts the correction at columns \(I\). The checker verifies \(M(0)x_*=0\), strict negativity of the final coordinate, and strict positivity of **all 96 leading principal determinants** after clearing a common positive denominator. In the two individual cases of §4 the same operation uses a selection of independent rows, tested on the entire original system afterward.

By continuity the minor stays invertible, and replacing \(M(0)\) by \(M(u)\) and \(P\) by its corresponding minor in this same projection gives exact kernel vectors with the same strict signs for all sufficiently small positive \(u\). The selected rows then have rank 124, so their kernel equals that of all transformed equations. Undoing the congruences and applying §§2–4 at \(u=1/\sqrt{k}\) proves the result.

## 6. Replay and scope

With CPython 3.12, NumPy 2.3.5 and python-flint 0.9.0 run `python -I -B -u check.py` from this directory, without optimization. The executable checks the finite algebraic assertions, not the angular argument, tail decompositions, lower argument or continuity. No numerical SDP solver is required. This uses the earlier even-order construction for its Chebyshev tails and the same strategy of row compression and degree-preserving lifting, but a different half-frequency ansatz and four changes of profiles.

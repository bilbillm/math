# Exact even-order formula from order eight on

Private AI-assisted extension, 15 December 2026. This note depends on Sections 1–4 and the compression argument of Section 5 of the frozen eventual-certificate bundle under `base/` (manifest SHA-256 cb6b949880942ec0fe5aa327a2ebd811d3abde0333995b9adecbc8bac3746ac2). It does not modify that bundle. The lower bound is the same previously checked Hermite comparison, reproduced in §6 of *Eventual exactness at even orders for a box relaxation*. This is computer-assisted mathematics, not proof-assistant verification or peer review.

## 1. Scope

Let \(e_N\) be the least nonnegative shift making the polynomial \((1-X^2)(1-Y^2)\) plus that shift a sum of polynomial squares plus \((1-X^2)\) times a sum of squares plus \((1-Y^2)\) times a sum of squares, each whole term of degree \(\le2N\). An infimum would give the same conclusion. No product multiplier is allowed. Then
\[
 \boxed{\displaystyle e_{2k}=\frac1{4s^2(s^2-1)},\quad
   s=(1+\sqrt2)k-1,\qquad \text{every integer }k\ge4.}
\]
This proves the proposal of [Baldi–Kočvara, §3.2 Problem 6, (10)](https://arxiv.org/html/2612.07255v1#S3.SS2) for all even orders \(N=2k\ge8\), with error sign opposite to relaxation value. We make no assertion here for equality at \(N=4,6\), for odd \(N\), or for Problem 5.

## 2. Reduction, ranks and exceptional tails

Use \(A(h)\), the \(582\times491\) system in the frozen note, with \(h=1/k\). An exact vector in its kernel having all 17 symmetric Gram blocks positive definite and last coordinate negative proves the upper bound, by rescaling the right side and using the angular lift. We are free to subject its row profiles to invertible transformations separately within each block; on the Gram variables these are congruences. The last component is not changed by a congruence.

The initial compression on **all** rows in the frozen checker, repeated here, proves \(\operatorname{rank} A(h)\le94\) at every \(h\ne0\). For arithmetic efficiency select 94 original rows by a modular evaluation at 1234. The choice alone is not a rank proof at a variable value of \(h\). Compress just those rows, do the first profile scaling, compress again, and apply the four-pivot change of profiles exactly as in the frozen checker. We use either of two final scalings of the four pivots:

1. \(F_1(h)\) multiplies them by \(h\) and compresses in \(h\);
2. \(F_2(u)\) sets \(h=u^2\), multiplies them by \(u\) and compresses in \(u\).

The suffixes are labels. At a nonzero parameter, each new system always describes a subset of the constraints after invertible changes of basis. **We use its solutions only after proving rank 94 at that parameter**. It then has the same kernel as the whole transformed system. In the special case \(k=4\) we bypass the selection altogether.

For the small exceptional lattice sizes, the construction in §4 of the frozen note remains polynomial. More explicitly, if \(S_\ell=U_{\ell-1}\), its unnormalized recurrence gives
\[
 R_m'=h^m D^m S_\ell^{(m)},\qquad
 \sqrt{C_{mi}}\,j_m=h^{m+1}D^{m/2}S_\ell^{(m)}\qquad(m<\ell)
\]
by differentiation of the Chebyshev equation. For \(m\ge\ell\) the right sides vanish; use zero for these profile entries, not a division by a vanishing normalization. In the cleared formulas for \(M_\ell\) every square involving \(R_m'\) either vanishes or carries the missing zero factor if \(\ell\le4\); the same holds for \(N_\ell\) if \(\ell\le3\). For \(k=4\), all four starred tails are zero: the full squared-norm sum (2) ends at \(m=3\), \(J_{4,4}=0\), and the cleared \(J_5\) term is zero. For \(k=5\) only \(U_1^*=C_{30}\,9j_4^2\) can be nonzero; the odd tails are already exhausted and \(J_{5,5}=0\). For \(k=6\) both lattices support \(m\le4\), \(J_{5,6}\) is defined, and the previous proof applies verbatim. These statements are after Chebyshev substitution. No polynomial value at a zero of \(D\) is determined by division: the cleared identities imply the polynomial ones by continuation.

## 3. Exact finite cases

For \(5\le k\le63\) evaluate \(F_1(1/k)\), clearing powers of \(k\). The file `small.json` supplies 94 pivot columns and an integer seed for each \(k\). The square pivot minor is certified nonsingular by reduction modulo \(10^9+7\) with the image of \(\sqrt2\) verified in the frozen code. Project the seed by the exact kernel formula of the frozen proof. Check the entire selected system over \(\mathbb Q(\sqrt2)\), the strict sign of the last coordinate and all 91 leading principal minors. This is a finite proof of the upper bound in each of these cases, by the rank argument of §2.

The reduced family need not have full rank at every specialization. For \(k=4\) use all original 582 equations, with the same profile changes as for \(F_1\) and denominator clearing, but now **substitute the actual Chebyshev polynomials**. The formal monomial indexed by \((i,j,a,b)\) is replaced by
\[
 z^i w^j\,T_4(z)^a U_3(z)^{2-a}\,T_4(w)^b U_3(w)^{2-b},
 \quad T_4(z)=1-8z^2+8z^4,\quad U_3(z)=8z^3-4z .
\]
Add its swap precisely if \((i,a)\ne(j,b)\), because the frozen array retained one representative of each orbit. The last two normalization equations are kept unchanged by this substitution. Coefficient collection can again retain just one representative of each swap orbit. The seed is projected using 11 independent rows; **all** resulting coefficients are rechecked, so no rank upper bound is needed for this case. The same 91 inequalities and the last sign hold. Every determinant test here is an exact sign test in \(\mathbb Q(\sqrt2)\), not a threshold on floating-point eigenvalues.

## 4. One certificate on the infinite tail

For \(k\ge64\) put \(u=1/\sqrt{k}\) and \(v=16u-1\). Thus \(-1<v\le1\). We certify the entire real interval \([-1,1]\). The following conditioning is convenient. Multiply each equation \(i\) of \(F_2(u)\) by the positive \(2^{e_i}\) recorded in the data. Apply a diagonal profile scaling by 30, except for the distinguished first profile in each of A and B, which receives factor 1. Thus each Gram column receives the product of its two factors, and the final scalar receives factor 1. Denote the resulting matrix by \(M(v)\).

In what follows \(\|Z\|_\Sigma\) means the sum of Frobenius norms of its Chebyshev coefficient matrices; for vectors these are Euclidean norms. This dominates the uniform pointwise operator or vector norm on \([-1,1]\). It is also submultiplicative by \(2T_iT_j=T_{i+j}+T_{|i-j|}\). No dimension-independent hidden constants are used.

### 4.1. A dyadic enclosure

The coefficient array of \(F_2\) has 65 powers (0 through 64, including zero padding). Its integer coefficients \(a,b\) for \(a+b\sqrt2\) have absolute values \(<2^{59}\); \(-48\le e_i\le0\) and all column factors are at most 900. Use the elementary expansion
\[
 ((1+v)/16)^j=2^{-5j}\left[\binom{2j}j+
                       2\sum_{\ell=1}^j \binom{2j}{j+\ell} T_\ell(v)\right].
\]
All weights are nonnegative and their sum is \(8^{-j}\). Replace \(\sqrt2\) by \(\lfloor2^{208}\sqrt2\rfloor/2^{208}\) and round the final Chebyshev coefficients of \(M\) to multiples of \(2^{-72}\), with nearest rounding. Call the result \(\widehat M\). In any entry of any coefficient, the first error is at most \(900\cdot 2^{59}\cdot 2^{-208}\sum_{j=0}^{64}8^{-j}<2^{-73}\); the second error is at most \(2^{-73}\). Therefore
\[
           \|M-\widehat M\|_\Sigma
           \le 65\sqrt{94\cdot491}\,2^{-72}<2^{-58}.
\]
The checker implements this conversion with integer arithmetic, dropping only trailing zero coefficients of the rounded result.

### 4.2. The two tests

The file `curve.npz` supplies integer arrays interpreted in the Chebyshev basis as follows:
* `ex`: the row exponents \(e_i\);
* `W`: \(2^{12}W\), where \(W\) is a constant \(491\times94\) matrix;
* `B`: coefficients of \(2^{36}B(v)\), a \(94\times94\) matrix polynomial of degree at most 12;
* `X`: coefficients of \(2^{42}x(v)\), a length-491 vector polynomial of degree at most 23.

The first test is the following list of rational inequalities, certified using exact products and upper integer square roots:
\[
\begin{aligned}
 \|W\|_\Sigma&<10,\quad\|B\|_\Sigma<2^{22},\quad\|x\|_\Sigma<64,\\
 \|I-B\widehat M W\|_\Sigma&<1/4,\qquad
 \|B\widehat M x\|_\Sigma<2^{-20}.
\end{aligned}                                                     \tag{4}
\]
In the checker each Chebyshev convolution returns **twice** the product; the divisor for the first residual is \(2^{72+12+36+1}\), for the second \(2^{72+42+36+2}\). The two upper numerators, in order, are
`23098731523802994763899216461946241` and `428765606029248868807206288438254829742`. Together with §4.1 this gives the pointwise bounds
\[
       \|I-BMW\|_{\mathrm{op}}<1/2,\qquad \|BMx\|_2<2^{-19}.
\]

The second test certifies positive margins for \(x\). On each of the four intervals \(v=(2i-4+2t)/4,\ 0\le t\le1,\ i=0,1,2,3\), convert \(x\) to degree-23 Bernstein coefficients. For a power \(t^m\), the coefficient at index \(j\) is \(\binom jm/\binom{23}m\) if \(m\le j\), otherwise zero. In each of the \(4\cdot24\) resulting vectors the last coordinate is strictly less than \(-2^{-11}\). Each Gram block minus \(2^{-11}I\) is positive definite, as verified by \(4\cdot24\cdot91=8736\) positive leading determinants after clearing positive integer denominators. Bernstein weights are nonnegative and sum to one, so these same strict margins hold throughout the interval. This is not a test at 96 sample points.

### 4.3. Correction

At each \(v\), \(BMW\) is invertible with inverse norm \(<2\). In particular \(M\) has row rank 94 and the square matrix \(B\) is invertible. Set
\[
             x^\sharp=x-W(BMW)^{-1}BMx .
\]
Then \(BMx^\sharp=0\), hence \(Mx^\sharp=0\) **exactly**. Moreover
\(\|x^\sharp-x\|_2<20\cdot2^{-19}\).
In a symmetric matrix reconstructed from its lower-triangle entries, the perturbation in operator norm is at most \(\sqrt2\) times this vector bound, less than \(2^{-11}\). The last scalar changes by less than this margin as well. Consequently all Gram blocks remain positive definite and the normalization has the correct sign. As \(u>0\), we can undo all congruences and use §2. This completes the upper proof for the infinite tail and hence for all stated even orders.

## 5. Reproduction

Use a 64-bit CPython 3.12 with NumPy 2.3.5 and python-flint 0.9.0; run `python -I -B -u all_even.py` from this directory without optimization. The program loads the pinned base checker as a module, does a fresh 582-row rank reduction, regenerates the two selected polynomial families, verifies the uniform certificate, and tests each finite case. The numerical optimizer and the numerical paths used for discovery are unnecessary for reproduction. All checks are integral; sizes and exponents in the input are fixed by the accompanying hashes. The finite steps and the analytic arguments have different scopes. No formal verification or journal acceptance is claimed.

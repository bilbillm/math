# Prior work and exact normalization

Targeted check: 15 December 2026. This is a comparison of statements, not an assertion that a global priority search is complete.

## What was predicted

Lorenzo Baldi and Michal Kočvara, [Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming, §3.2, Problems 5 and 6](https://arxiv.org/html/2612.07255v1#S3.SS2), arXiv:2612.07255v1, equations (9) and (10), Tables 6 and 7. They gave numerical predictions for the signed lower bound at order ω. For Theorems A and B, N=ω; our positive error is the negative of that bound. In Problem 5 the predictions concern (1−X)(1−Y) under four linear inequalities. In Problem 6 they concern (1−X²)(1−Y²) under two quadratic inequalities. Interchanging the objectives, allowing products of generators, or replacing order by the total degree budget changes the problem or the normalization.

- Problem 5 was tested from order 3 through 16. Formula (9), after the sign change and N=k+1, gives the first right side of (1) in the paper.
- Problem 6 was tested from order 3 through 21. With β=√2−1, α=2β, the predicted shift is (α⁴/4)/((N−c)²((N−c)²−α²)), with c=1 for odd N and c=α for even N. The original report qualifies numerical agreement for even orders from 8 onwards. Orders 4 and 6 are covered by the lower inequality here, not asserted to be equalities.
- Taking the leading term in these expressions predicts β⁴ and 4β⁴. Theorem A proves both asymptotics with a relative error O((log N/N)^(2/3)); it does not supply a second term. Theorem B proves one direction of the finite predictions. These are the numbered **examples** in §3.2, not the paper's Conjectures 1–3.

## What was already known

1. L. Baldi and L. Slot, [Degree bounds for Putinar's Positivstellensatz on the hypercube](https://doi.org/10.1137/23M1555430), SIAM J. Appl. Algebra Geom. 8 (2024), 1–25; [preprint](https://arxiv.org/abs/2302.12558v3). Theorem 4 and §5 already use the quadratic product and its positive shifts. The older lower degree exponent is 1/8.
2. A. Taveira Blomenhofer et al., [Optimal degree bounds for sum-of-squares representations](https://arxiv.org/html/2610.24638v1), Theorems 2.10 and 2.12. Their two bounds give the sharp fourth-power error order for Problem 6. Theorem 2.19 gives the corresponding big-O for the linear description by LICQ. The elementary quadratic substitution in Section 1 transfers the order lower bound. Thus **the order of decay is not the asserted advance**. The existing formalizations concern those earlier results, not the constants proved here.
3. D. Goel, [Where Schmudgen Needs Degree 2, Putinar Can Need Unbounded Degree](https://hexagonmath.org/pdf/2612.00320v2#page=8), Remark 2.2, already uses a closely related quadratic pullback from the cube to a simplex for the order bound. The present odd-order observation uses two square presentations, not that simplex problem. The pullback technique is not claimed as new.
4. The nearby work of Zhao and Gan [on analytic sums of squares](https://arxiv.org/html/2610.26976v2#S10.SS4) treats rate estimates including quartic obstructions on the torus. A general upper or lower rate does not yield these exact single-generator square constants.

## Search scope and limitations

Searches in publicly indexed sources used the preprint identifier and authors, “Problem 5”, “Problem 6”, the Baldi–Slot example, sum-of-squares / Lasserre hypercube errors, exact constants, Chebyshev and quadratic pullback terminology. Targeted queries included arXiv, Hexagon, MathOverflow, indexed GitHub and Lean/Mathlib material. Adjacent hits on the general transverse-contact conjecture and the preordering are not the same two asymptotics. The targeted pass did not locate a matching proof of these two leading constants or the finite comparisons. Search engines can miss very recent preprints, non-indexed repositories and other formulations. The first source above already predicts the constants, and is expressly credited.


# Algebraic obstruction for a five-sphere example

This package targets the example on page 19 of *Local limits and a quartic dichotomy for sums of squares*, review manuscript with original PDF SHA-256 `eddfaf7d30d92eefb392f62e47da422304b1790c29b5e938d09b5200eb9f0bfc`. The paper is not needed to compile this file. Its asymptotic theorems, all Fourier machinery, and the separate work on Putinar certificates at corners are **not formalized here**. The file is an AI-created mathematical artifact, not a claim of human peer review.

Use namespace `LocalLimits.Hidden`. The four-vector y has real coordinates a,b,c,d. The polynomial P is the Choi–Lam form `CL` plus `q y ^ 2 / 64`, where `q` is the sum of four squared coordinates. The corresponding function `hidden x y` is (x−q(y))²+P(y). Ordinary SOS means a finite collection of elements of `MvPolynomial (Fin 4) ℝ` whose evaluations squared sum pointwise to the target for **all** real y. This is not a representation modulo a sphere constraint.

## What was checked

* `extract_squares`: for any finite family of univariate real polynomials with squared sum c·t^(2k), the squared k-th coefficients sum to c. It neither bounds the degrees of the factors nor assumes homogeneity of the input factors.
* `ray` identifies the first three coefficients of a multivariate polynomial along rays: constant, linear and quadratic. This is what allows the test on homogeneous quadratics to exclude all polynomial SOS representations.
* `ell4_pos`, `ell4_pert`: a signed combination of 24 point evaluations is nonnegative on squares of quadratic forms but evaluates to −33/16 on P. The normalization is four times the paper’s quartic functional. The positivity proof is an explicit algebraic decomposition.
* `not_quadratic_sos`, `not_polynomial_sos`: the two non-membership statements. `CL_nonneg` and `pert_zero` provide nonnegativity and the sole zero of P (also see `pert_nonneg`).
* `poles`: the zero set of the example on the five-sphere. `hidden_on_kernel` exhibits a sum of weighted squares at x=0; `hidden_on_valley` evaluates the curved substitution x=q(y). `normal_completion` is the displayed polynomial expansion, not a theorem about limiting models.
* `restricted_sos` and `exposed_not_sos` use the same `SOS` predicate. They prove respectively the existence at x=0 and the impossibility at x=q(y).

## Reproduction from source

Use a fresh extraction, Bash, git, Python 3, sha256sum (or shasum), and elan with Lean 4.36.0. The pinned Lean release commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. If the corresponding Mathlib checkout is not already available, prepare one outside this package; this step needs network access and disk space for Mathlib and its cache.

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib4 && lake exe cache get)
MATHLIB_DIR="$PWD/mathlib4" bash check.sh
```

Alternatively point `MATHLIB_DIR` to an existing clean checkout of exactly that revision with compiled dependencies. The script checks three input digests, the Lean pin, Mathlib's revision and tracked tree, and the eight dependency commits and tracked trees. It copies the Lean source into a fresh temporary directory and compiles it, reusing the installed library objects, not an object file for the example. The proof checker rejects warnings, errors, missing reports, or nonstandard axioms in the 14 reported theorems. The final output should be:

```text
PASS: 14 reports; only propext, Classical.choice, Quot.sound.
```

The included `clean.log` is the unchanged output reproduced twice, the second time in a separate fresh run. SHA-256: `b280763488ab7b8c174d516e5448f5875212c76e4e72cb31adbe09eec2b163f3`. A different platform may change the reported architecture in the banner. Source SHA-256: `3257f8552f2ee284cc491e29dbdfcd0643c92f93c28a0f3c1af1b76a17dbfdc0`.

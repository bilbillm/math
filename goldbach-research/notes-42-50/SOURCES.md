# Sources, dependencies and nearby work

These are comparisons, not claims of first discovery. In references to this archive, note numbers are historical manuscript numbers. The full papers, current as of 15 December 2026, are listed in [the index](README.md). The original bibliographic comparisons follow, with cross-links adapted to this compact edition.

## 42–43 · Semiprime discrepancies and a correlation transition

Both papers use ordinary additive representations, not the
Mobius-weighted B22 variables. All prior citations below are
external; no third-party project is required to run the finite
checks. This is a scope comparison, not a priority certificate.

### Proof inputs

* [Montgomery and Vaughan, *Multiplicative Number Theory I*, Chapter 11](https://doi.org/10.1017/CBO9780511618314.013).
  The classical Siegel–Walfisz theorem is used only for
  logarithmically bounded moduli at the long-prime scale.
  The resulting constants need not be effective.
* [Vaughan, *The Hardy–Littlewood Method*, Chapter 3](https://www.cambridge.org/core/books/abs/hardylittlewood-method/goldbachs-problems/E49244D482D09C24007BC8895CDC0161).
  Classical background to the circle method and the prime
  decomposition. Note 42, Lemma 3, supplies the particular
  minor-arc and averaging argument used here.
* The ordinary prime number theorem, Mertens' formula for
  prime reciprocals, partial summation, Parseval, elementary
  divisor bounds and the Chinese remainder theorem also enter.
  No recent Dirichlet critical-line input is required.

### Closest comparisons considered

* [Crişan and Erban, Theorem 2.3](https://arxiv.org/pdf/2006.16491)
  treats semiprime density, including its Meissel–Mertens
  constant. We are comparing discrepancies after subtraction
  of a product prediction for additive counts.
* [Evans, published article](https://doi.org/10.1017/S0305004122000251)
  and [preprint](https://arxiv.org/pdf/2102.12297) treat
  averaged semiprime differences, including small-factor
  restrictions and substantially shorter shifts. Note 43
  concerns the joint transition about fixed baselines, not a
  stronger shift range.
* [Aquila, 2612.01859v1, pp. 1 and 6–7](https://hexagonmath.org/pdf/2612.01859v1)
  uses the uniform-even profinite law for the ordinary Goldbach
  singular series, with convergence of all fixed moments,
  for tiny-summand prime pairs. The marginal singular-series
  law is not claimed here. Note 42 adds joint variables F and
  Z for the semiprime discrepancies, keeping the bit at 4.
* [Yong Li, 2612.02050v1](https://hexagonmath.org/pdf/2612.02050v1)
  gives lower bounds over varying cofactors at one fixed
  even sum. Here both representation errors vary with the
  target, using the same factor rule in both columns.
* [Caraccioli Abrego, 202510.2442](https://www.preprints.org/manuscript/202510.2442)
  describes a different smooth-weight pointwise claim for
  two semiprimes. Neither that claim nor its proof is used.
* Note 41 is mentioned
  only for comparison: fixed-ratio polynomial factor bands,
  different log-weight variants and different analytic input.
  Its estimates are not dependencies of Notes 42 or 43.

## 44 · The zeta exponent of the raw physical B22 sum

## The quantity

The original labels and gates come from the B22 line. See
[the separated decomposition, PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)
and [the separate catalogue results, PR 9996](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9996).
The exact line being studied is P in equation (1) of
Note 38. That note and
Note 39 are mentioned only
to identify P and contrast the corrected P − L. They are
not dependencies. No primitive Dirichlet L-function theorem
or external Lean repository is needed for the equivalence.

### Prior context, not a priority finding

* [Coppola, Murty and Saha](https://arxiv.org/pdf/1612.03136)
  and [Coppola and Murty](https://arxiv.org/pdf/1705.07193)
  treat finite Ramanujan expansions and shifted convolutions.
  The expansion of the short divisor sum is standard.
* [Granville, Koukoulopoulos and Maynard](https://arxiv.org/abs/1606.06781)
  study moments of sieve weights and their smoothings;
  [Aquila](https://hexagonmath.org/pdf/2611.01098v1) studies
  fractional moments of a sharp Möbius divisor sum on
  integers and reflected primes. Here the raw signed count
  has two such labels, each with a moving prime cofactor.
* [Granville, 2007](https://dms.umontreal.ca/~andrew/PDF/GoldbachFinal.pdf)
  must be read with the [2008 corrigendum](https://dms.umontreal.ca/~andrew/PDF/CorriGoldbach.pdf),
  which qualifies the original proof. The present argument
  does not use the disputed estimate.
* [Bhowmik and Ruzsa](https://arxiv.org/pdf/1711.06442)
  and [Goldston and Suriajaya](https://arxiv.org/pdf/2110.14250)
  are comparisons for ordinary additive averages and zeta
  zeros. See [Nguyen](https://arxiv.org/abs/2409.13368)
  on several primes and [Ikeda and Suriajaya](https://arxiv.org/abs/2405.04315)
  on multiples. Relations of Goldbach averages to RH are
  not new. The question here concerns the raw physical
  moment in a particular moving-label decomposition, not
  the usual summatory error of Goldbach representations.

The proof uses classical PNT with its usual remainder, elementary
orthogonality, standard complex analysis, Perron summation,
first and second derivative estimates and Fourier analysis.
The critical line is not assumed for the displayed equivalence.

## 45 · A lattice prediction for moving B22 boxes

The following sources are comparisons, not claims that no
earlier result touches the same problem.

* [Coppola, Murty and Saha](https://arxiv.org/pdf/1612.03136)
  introduce finite Ramanujan expansions in their analysis
  of shifted convolutions. [Coppola and Murty](https://arxiv.org/pdf/1705.07193)
  further study finite and shift expansions. The identity
  summing c_q(n) over q dividing a common modulus is
  elementary, and the congruence density in this note is
  not claimed as new.
* [Coppola and Laporta](https://arxiv.org/abs/1503.07502)
  and their [second paper](https://arxiv.org/abs/1612.08628)
  study sieve functions in arithmetic bands, including
  applications to correlations. See also [Coppola on Selberg
  integrals](https://arxiv.org/abs/0709.3648).
* [Kim](https://arxiv.org/abs/2310.00668) obtains shifted
  asymptotics for multiplicative convolutions using additional
  hypotheses. The present theorem does not require multiplicative
  arrays, but it assumes the precise B22 factor ranges and
  a free integer factor at least of order N^(3/16). It is
  not a general result on all multiplicative convolutions.
* The mixed-difference multiplier originates here from the
  earlier Note 37, Section 2;
  [Note 44](papers/44-raw-zeta.pdf) identifies the physical
  profile and proves the equivalence between the raw plus
  moment power bound and ordinary RH. The elementary parts
  needed for the present proof are included in the text.
  The stronger analytic inputs used elsewhere in this series
  do not enter Theorems 1–2.
* [Goldbach project PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)
  records a signed pointwise problem in a different, deep-arc
  expression. No claim to close or submit that task is made.

## 46 · A fourth-moment test behind the raw B22 second moment

* The connection between weak Mertens, simplicity of zeros
  and negative moments at zeros is classical. See Titchmarsh,
  *The Theory of the Riemann Zeta-Function*, Ch. XIV, and
  [Ng, (7), (8) and Theorem 1(iv)](https://arxiv.org/pdf/math/0310381).
  Ng obtains weak Mertens conditionally from RH and a
  Gonek–Hejhal type hypothesis. The weak Mertens statement
  there concerns a **quadratic**, not a fourth, moment.
  [Bui, Florea and Milinovich](https://doi.org/10.1112/blms.13092)
  give further implications for negative discrete moments
  and bounds for subfamilies of zeros.
* [Hu et al., Corollary 2.9](https://doi.org/10.1017/S0305004124000306)
  use a zero to obtain an Omega result for a Mertens-type
  function. Here a causal convolution extracts a single
  pole on every sufficiently long prefix. It gives the
  quantitative fourth-power lower estimate (14).
* [Aquila](https://hexagonmath.org/pdf/2611.01098v1)
  studies fractional moments of one sharp Möbius divisor
  weight on integers and reflected primes. Here two
  labels carry such weights in a signed pair count;
  (1) compares its mean square to a different moment.
* [Note 44](papers/44-raw-zeta.pdf), Sections 5 and 6, supplies
  the ordinary reciprocal-zeta estimate. [Note 45](papers/45-lattice-volume.pdf),
  Theorem 2 and Section 6, supplies the physical-to-arithmetic
  comparison. No input on nonprincipal Dirichlet characters
  or zero-location assumption is used here.
* [Goldbach project PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)
  concerns a different pointwise deep-arc expression. There
  is no claim of completing or submitting that task.

These comparisons identify adjacent results, not a priority
claim or an exhaustive classification of the literature.

## 47–48 · The raw B22 moments: a threshold and a conditional constant

* [Ng](https://arxiv.org/pdf/math/0310381), Lemma 3
  and Theorems 1–3, gives the good heights for Perron
  and conditional results on weak Mertens and the law of
  the scaled unweighted summatory Möbius function.
* [Akbary, Ng and Shahabi](https://arxiv.org/pdf/1306.1657),
  equation (1.17), Corollary 1.6(i) and its proof in Section 4,
  already consider the exact signal E here at parameter 1,
  with the corresponding residue coefficients. Their
  hypotheses for its limiting distribution include RH
  and the exponent θ < 3−√3 in (1.15). The threshold
  comparison uses fourth means, two coupled components
  and a particular odd-prime law. The conditional note
  uses a fourth-norm estimate; one of its sufficient
  conditions permits growth X^(3/2)/log(X)^(2+ε) in J.
* [Aggarwal, Banerjee and Gupta](https://arxiv.org/html/2608.13172#S3),
  Theorem 3.4 and Corollary 3.5, demonstrate fourth-mean
  almost periodicity and resonance formulas in a different
  arithmetic setting with Voronoï square-root frequencies.
  Thus the resonance principle itself is not a novelty claim.
* [Bui, Florea and Milinovich](https://doi.org/10.1112/blms.13092)
  and [Sun](https://hexagonmath.org/pdf/2612.01918v1)
  include negative moments for selected zero families. These
  do not supply the all-zero condition needed by Note 48.
* The [physical comparison](papers/45-lattice-volume.pdf)
  and [fourth-mean test](papers/46-mertens-fourth.pdf)
  are enclosed with [their earlier dependency](papers/44-raw-zeta.pdf).
  [Project PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)
  concerns a different, pointwise deep-arc expression.

These comparisons are not an exhaustive search or a claim of priority.

## 49–50 · Pointwise B22 windows and the size of both signs

Earlier Note 31 supplies the moving
endpoint argument (Sections 2–4) and the unfiltered physical/deep
comparison (Section 5). Only its marked input, not its old
unmarked mass bound, is needed for the new proof. Section 6 of
that earlier note, with an external zero-free input for a different
large-value question, is not used.

The [project's balanced proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794)
by skayla2007 is essential prior work. See the [marked-row source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean)
at 0289fff902091c3fd642b3aa24edab05cd260261;
use the named theorem marked_row_pairing_verified rather than line
numbers in a viewer. This uses upstream major and minor Chowla
inputs. We use it as an external theorem, not a proof tree rebuilt
in this packet. See rough_short_first_moment for the predecessor
tilt estimate and explicit 1193/14000 saving at the shortened scale.
In Note 31's Section 5 the previous local formal texts are
ComparisonsR1.lean SHA-256
4e73fe39a9f2a72bebae8f3d2d54e0763cba573e922f494747621b465cbde8a0
and B22SeparatedVaughanMixed.lean SHA-256
7bb37e0a99ebda6a7580076ea16bdac48400b383f16208905738e298ec0acfb8.
These are dependency fingerprints, not a new formal replay.

[Ford, Theorem 1](https://arxiv.org/pdf/1901.02548#page=1) already
has the corresponding exponent at width log 2 for unsigned
existence. [Ford's earlier work](https://doi.org/10.4007/annals.2008.168.367)
uses isolated divisors. [Granville, Koukoulopoulos and Maynard](https://arxiv.org/abs/1606.06781)
study sharp weights and tilted moments. [Aquila](https://hexagonmath.org/pdf/2611.01098v1)
treats signed fractional moments on ordinary integers and reflected
primes, including a stable-sign type of isolation argument.
[Hildebrand](https://doi.org/10.4064/aa-44-2-109-140) is an earlier
rough first-absolute-moment reference, cited as such by Aquila.
The claims here concern simultaneous cutoff and interval-width
dependence, the pointwise B22 least-prime profile, and separate
positive and negative contributions of actual two-label prime pairs.
We make no claim of priority for the numerical constant, the methods,
or the previously established inputs.

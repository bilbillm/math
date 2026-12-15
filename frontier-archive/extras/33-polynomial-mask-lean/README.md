# Lean: one localization lemma for archive No. 33

This bundle checks the finite binomial mask used as an input to
[No. 33, §2](https://github.com/bilbillm/math/tree/347a57c51f6b44490f617bbba9e52248e87d4a35/frontier-archive/33-regular-nonconvex-bulk).
It is not a Lean proof of the nonconvex bulk theorem, the uniform-norm
limits, or the sampling theorem. The complex analytic choice of
neighbourhood and the asymptotic theorem are outside the formalization.

The six declarations report the complement, the real interval bounds,
the two exact exponentially weighted binomial inequalities, and the
two rational-moment power bounds under stated gap hypotheses. The
latter give a geometric decay bound when the supplied ratio is less
than one. The companion cutoff threshold is \(k+1\), not \(k\).

## Replay

Use Python 3.11+ and Lean 4.36.0. Mathlib and its eight transitive
Lake dependencies are not redistributed here. The sources are fixed to
Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
In that Mathlib source directory, install or build its official cache
for the five imported modules:

~~~bash
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Nat.Choose.Sum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
~~~

From this bundle with a native Git checkout of Mathlib:

~~~bash
sha256sum -c SHA256SUMS
bash check.sh /path/to/mathlib4
~~~

If using the [official pinned GitHub codeload archive](https://codeload.github.com/leanprover-community/mathlib4/tar.gz/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
instead of a Mathlib Git checkout, extract it to a directory outside a
Git worktree, load the same Mathlib cache and pinned dependencies, and run:

~~~bash
MATHLIB_SOURCE_ARCHIVE=/path/to/mathlib.tar.gz bash check.sh /path/to/extracted-mathlib
~~~

The archive route checks the byte digest and all Mathlib `.lean` source
files used for the official-cache environment. The native route checks
the Git commit and tracked source. Both verify the eight Git dependency
pins and compile the supplied source in a fresh directory. The Lean
source itself was independently recompiled from a fresh directory against
the pinned archive/cache. Standard axioms are the only reported ones.
The bundle does not assert any additional blanket code license.


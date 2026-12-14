# A sub-half bound for long five-uniform tight cycles

[中文](README.md) · [Manuscript](paper/FiveUniformCycles.pdf) · [TeX](paper/FiveUniformCycles.tex) · [Formal theorem map](FORMAL.md) · [Prior work](PRIOR-ART.md)

Fix any $L\ge100$ not divisible by five. The ordinary Turán density of the five-uniform hypergraph whose edges are the cyclic blocks of five consecutive vertices satisfies

$$
0.49614105 < \pi(C_L^{(5)}) \le \frac{996652441}{2000000000}=0.4983262205 < 1/2 .
$$

The lower bound is an evaluation of [Sankar’s iterated construction](https://arxiv.org/pdf/2411.01782v3#page=46) at the first-part ratio 0.6482. The contribution studied here is the **upper** bound. This does not prove the predicted exact density or determine the extremizers. The length cutoff is sufficient; no sharpness claim is made.

## Why seven positions suffice

If a sequence of short exchanges connects all five positions of one edge, a periodic walk of the forbidden length can be formed. Separation gives a minority of one or two slots at each occupied core. Testing its transported mark on immediate neighbors suffices; the mark actually chosen at another core need not agree with it. On seven positions the complement of a five-set is a pair, so the occupancy patterns can be represented by graphs. Additional terms in the score become squares after averaging two conditionally independent tests. Their total expectation is nonnegative.

The Python certificate enumerates 1,044 graph representatives. There are 325 admissible representatives and 12,321 local score choices in them, counting the single choice at each empty core. The largest integer score is 3,139,455,189,150, divided by $21\cdot30\cdot100000^2$.

## Reproduction

From this directory, run:

```sh
bash check.sh
```

Requirements: [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0), Bash, Python 3.10+, cmp, and sha256sum or shasum. Install the pinned compiler first. No Mathlib, optimizer, external Python dependency or downloaded build artifact is required. To run only the integer enumeration, use `bash check.sh --python-only`.

The full script reconstructs all generated Lean sources in an empty temporary directory, checks every source against the [pinned digests](formal/LEAN-SHA256), and compiles 81 modules serially. No prebuilt project modules are used. The 19 axiom reports are checked against the standard set. Python supplies hints, not logical assumptions. See [the formal map](FORMAL.md) for the two precise top-level results, including the finite error and the different proof of the last step.

**Scope and disclosure.** The unchanged manuscript was reviewed internally before completion of the Lean supplement and states its status at that point. The accompanying Lean sources prove the two upper bounds in finite form. The cited lower bound, existence of the ordinary limit as an abstract real number, historical priority and the exact-density question are outside that formalization. The derivation, numerical search for integer weights, implementation and writing were substantially AI-generated. Internal project review is not journal peer review.

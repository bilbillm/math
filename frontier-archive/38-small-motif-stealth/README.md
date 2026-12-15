# Small motifs cannot improve body-centred cubic stealth

[English paper (PDF)](SmallMotifStealth.pdf) · [LaTeX](SmallMotifStealth.tex) · [中文导读](SmallMotifStealthGuide.pdf) · [Archive index](../README.md)

A periodic pattern places at most three distinct positively weighted sites in an arbitrary full-rank three-dimensional period. At a fixed site density, its diffraction gap is no larger than that of the body-centred cubic (BCC) lattice. Equality forces BCC and constant weights, even when the chosen period has several site classes. Equivalently, for Parseval sampling of the Fourier unit ball, the least density in this class is exactly `4√2`. The paper also gives a two-site Hermite bound in four dimensions. It says nothing about arbitrary motif sizes.

The single-lattice BCC optimum is classical. [Sütő (2005), after Eq. (14)](https://arxiv.org/html/math-ph/0508004v2) previously asserted the periodic threshold in a ground-state formulation; the inference from a short reciprocal vector alone does not address a vanishing motif amplitude. [Sütő’s follow-up, §II, Theorem (i) and Remark 2](https://arxiv.org/html/math-ph/0608041v3#S2) constructs unions of individually gapped lattices. [Torquato–Zhang–Stillinger, §VI/Table III](https://arxiv.org/html/1503.06436v2#S6) gave earlier numerical BCC and motif comparisons. The proof here handles cancellations for the stated small positive motifs. The manuscript discusses the scope and other prior work.

AI-assisted paper proof, independently checked twice internally. Not Lean-formalized or externally peer reviewed. Run `sha256sum -c SHA256SUMS` here to verify the files. For the TeX sources, use XeLaTeX (twice, shell escape disabled) in a separate working directory; the guide uses Noto Serif CJK SC.

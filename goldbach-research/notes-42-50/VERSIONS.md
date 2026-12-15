# Frozen texts and verification scope

These are paper arguments, not complete Lean developments. For each of the nine entries, two separate internal AI reviews of the frozen mathematical text reported no outstanding material objection. They are not independent human referees, and the record does not certify that all errors have been found. No website acceptance or points are claimed.

The hashes below identify the exact source texts reviewed **before** typesetting. To avoid duplicate editions this directory distributes the original reading PDFs and TeX rather than another Markdown copy. The two hash sets serve different purposes: only [SHA256SUMS](SHA256SUMS) authenticates files present here. The PDF and TeX are byte-identical to their first delivered editions, renaming paths only. The review fingerprints are historical identifiers, not a way to regenerate or verify inaccessible source texts.

| Note | Historical reviewed-text SHA-256 | PDF pages in volume |
| --- | --- | --- |
| 42 | cd5da934c4f11c5793f3d2a26a6f31cc5f2fef8cad1ecad1c5b744b9794261d6 | 1–7 |
| 43 | e125debf161c37486aa678a99c28b5c8b63199fea6bd5ee2e21d7b3623b1a976 | 8–12 |
| 44 | e50df59927f6133528fb2c7fd5b012a5d39f2c59645e6ffc0e07ca07aa92f2e4 | 1–7 |
| 45 | 0b0021424aa4ab232f8d80eb1d32c54df185508ae0625ce4a20711a08113c7c3 | 1–7 |
| 46 | 44952f2c14c7d253177f8cc8cc4b5a8b3b305a667d0c9eec7306ed604b712557 | 1–6 |
| 47 | 01e18e8a2bd4f8fd6af0cc15f7f779ccd3e9054facf32d3778529bc807ed0933 | 1–6 |
| 48 | f2fed956ae29355d74f4327c571a778cc2644075bd7f2b72a1389485c71bb387 | 7–11 |
| 49 | fdbc415f6d903547d6124e20bf120306ceaaf0148ccb8735dd1e3b4dfb8f6cdd | 1–5 |
| 50 | fd905d8b6565f9ce0f784d940449946ad8185ceadfc6720a9ad6788b5de34c09 | 6–11 |

## Earlier dependencies and comparisons

These older notes are outside the scope of this selection. References to a frozen text in the typeset reading copies refer to the original research packets. Note 31, Sections 2–5, supplies the marked-row argument and comparison used by Note 50. The older comparison and proof inputs are itemized in [SOURCES.md](SOURCES.md). Other entries below are context, not extra new results in this release.

- MovingWindows-31: 304a5c42c29ff034d97fdab073018644aa9926de287bf5e9bb3ca175322da70a
- BoxVariation-37: 639a3400425b34e4f79489b128480ac14b5f68472ddd2acc73d4a73e8518d519
- PhysicalCorrection-38: a15412af54d0b57bd601687b4dc2902735477b76aa47d1365973d53140613044
- PhysicalMoment-39: 1a368300f5d79d48a6860d87bf51a268c62f1158541b458eb4918b79a18fa0c6
- LogAngles-41: a93273c9eadffec69c6e9f830f6a72727777d09e52121f7f4928d84c4f7fcfd5

## Reading the statements

* Notes 42–43 concern specified semiprime **discrepancies**, not raw counts. No zero-distribution hypothesis is required.
* Note 44 gives a limsup and an equivalence with ordinary RH. It does not prove the matching power upper bound. Note 45 keeps a real arithmetic main term, without setting a zero parameter to 1/2.
* Note 46 gives an all-scale exponent and a fourth-moment equivalence, not the corresponding upper estimate. Note 47 characterizes attainment, allowing an infinite threshold.
* Note 48 is **conditional**: ordinary RH, simple nontrivial zeros and the additional summability in (1). Its shrinking-interval results have their own stronger conditions.
* Note 49 proves a rough-integer estimate and stable separate signs. Note 50 uses the upstream marked-row theorem as an external result; the unfiltered deep comparison uses Note 31. Its even-even extension is for the physical sum. Its two separate lower bounds are for almost all targets, not a lower bound for the signed sum.

## Finite verification

The six Python scripts retain the finite calculations and assertions of the accompanying checks. The source-version checks now address just the matching PDF and TeX files in this directory. They use local files and the Python standard library only. Run them as in [README.md](README.md). Checking finite algebra does not validate the analytic inequalities.

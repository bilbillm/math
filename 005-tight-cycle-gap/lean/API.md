# Lean declarations for the additive error

The two sources add **2,632 lines** to the original [finite-host setup](../../004-tight-cycles/lean/API.md). All code uses Lean 4.36.0 and Mathlib commit [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The headers below omit the proofs. Unless bound explicitly, `r q M` are implicit natural indices. Alphabet variables have type `X : Type`. See the source for the section variables.

## The point of the quantifiers

[PointerGap.lean, lines 1455–1466](PointerGap.lean#L1455), namespace `Tight.Ptr`, [paper](../paper/AdditiveError.pdf) Theorem 1.1:

```lean
theorem sharp_additive {r : ℕ} (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q →
      (r:ℝ)*q+c < sidExp r q ∧ sidExp r q ≤ (r:ℝ)*q + Turn.extra r

theorem triple_sharp :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q →
      3*(q:ℝ)+c < sidExp 3 q ∧ sidExp 3 q ≤ 3*(q:ℝ)+251
```

`Turn.extra r = max (3^r) (r+(10*r+1)*2^r)`. The constant `c` is chosen **before** `q`. In contrast, the witness host can depend on the length. There are no hypotheses about conjectures, witnesses, asymptotic estimates or other external results in these headers.

* `Tight.sidExp r q` is the supremum of nonnegative real exponents attained by finite simple hosts with positive homomorphism density. It is not defined using the upper or lower bound.
* `Tight.vol (edge r H)` samples $r$ vertices uniformly **with replacement**. A repeated vertex within an edge fails that test. `Tight.homDensity r q H` samples all $rq$ positions uniformly with replacement, not just the injective placements of a cycle.
* Positions are `Fin q × Fin r`, with the register (second coordinate) updated first. A cyclic window in register order is a cut of two consecutive blocks. `Tight.hom_valid` identifies this test with the finite-host one. `Tight.cycle_eq` identifies the kernel trace with the valid-word fraction.
* The unchanged file [TightCycles.lean](https://github.com/bilbillm/math/blob/d59fa9b37dadf3b29efb40270b7c66ab37b44b4b/004-tight-cycles/lean/TightCycles.lean) supplies those definitions, finite averaging, the complete-box inequality and a strict witness theorem used for finitely many short lengths. Its older square-root error is **not** assumed to be a constant.

## Ordered count and upper bound

[BoundedGap.lean](BoundedGap.lean), namespace `Tight.Turn`. The counting statements use `[Fintype X] [Nonempty X]`. The code permits `r = 1` in the ordered count. For a non-symmetric predicate `E` the register order, not the left-to-right order in the moving window, is essential.

```lean
def budget (r q M : ℕ) :=
  (2^r * (4*r+1)) * M + (M + 2^r) * (r * (q+1))

theorem tight_cycle_pow (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q) :
    vol E ^ budget r q M ≤ cycle E q ^ M

theorem tight_cycle (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q) :
    vol E ^ ((budget r q M : ℝ)/M) ≤ vol (fun z : Fin q → Tuple r X => valid E z)

theorem ordered_upper (E : Tuple r X → Prop) (hr : 0 < r) (hq : 2 ≤ q) :
    vol E ^ (r*q + extra r) ≤ vol (fun z : Fin q → Tuple r X => valid E z)

theorem hypergraph_upper (H : Finset X → Prop) (hr : 0 < r) (hq : 2 ≤ q) :
    vol (edge r H) ^ (r*q + extra r) ≤ homDensity r q H

theorem additive_upper (hr : 2 ≤ r) (hq : 2 ≤ q) :
    sidExp r q ≤ ((r*q + extra r : ℕ) : ℝ)

theorem bounded_gap (hr : 3 ≤ r) (hq : 2 ≤ q) :
    (r:ℝ)*q < sidExp r q ∧ sidExp r q ≤ (r:ℝ)*q + extra r

theorem triple_gap (hq : 2 ≤ q) :
    (3:ℝ)*q < sidExp 3 q ∧ sidExp 3 q ≤ (3:ℝ)*q + 251
```

| Paper | Where to look |
|---|---|
| Lemma 2.2 | [`optimal`, `widest`, `grow`](BoundedGap.lean#L46). The derivative of the bonus is encoded as a finite difference. |
| §2.1 | [`step` to `trace_eq`](BoundedGap.lean#L223). Individual steps are symmetric, not their ordered product. |
| Lemma 3.1 | [`charge`, `choose_f`, `choose_g`, `extend`, `find_access`](BoundedGap.lean#L536). Phase $-g$ is represented by $n-g$ with $n=rq$. |
| §3.1 | [`few` through `trace_bound`](BoundedGap.lean#L718). Bad pairs, two sweeps and the cyclic product, including length-zero remainder. |
| Theorem 2.1 | [`weak_count` through `tight_cycle`](BoundedGap.lean#L936). A positive $w$ satisfying $w^M=\delta^{2^r}$ represents the fractional power. Tensor powers remove factors independent of the host. |
| Theorem 1.1, upper | [`pay_budget` through `triple_gap`](BoundedGap.lean#L1082). For $q=2,3$ the complete box suffices. The strict lower inequalities here still use the earlier strict theorem. |

## A uniform positive lower error

[PointerGap.lean](PointerGap.lean), namespace `Tight.Ptr`. In the first two declarations `[NeZero r] [NeZero M] [Fintype X]` are section variables and `f : Pos q r → X`. Here `M` is the finite coin size, unrelated to the upper-bound parameter.

```lean
theorem marginal {S : Finset X} (hs : S.card = r) :
    vol (fun w : Outcome X M r => game w S) = base r

theorem injective_upper (hr : 3 ≤ r) (hq : 2 ≤ q) (hm : 2 ≤ M) (hf : Injective f) :
    vol (fun w : Outcome X M r => ∀ i, game w (region f i)) ≤
      (base r / (1 + ratio M r/r))^(q*r) * series q r (ratio M r)

theorem series_le {β : ℝ} (hβ : 0 ≤ β) :
    series q r β ≤ (r:ℝ) * mass q r β

theorem majorant [NeZero r] [NeZero q] {β : ℝ} (hb : 0 ≤ β) (hl : β < 1) :
    series q r β ≤ (r:ℝ) * hits q r β +
      r * ((1/(1-β))^q - (1+β)^q)

theorem choose_M [NeZero r] [NeZero q] (hr : 3 ≤ r) (hq : 30000 ≤ q)
    (hl : 2*r ≤ q) (ht : threshold r ≤ q) :
    ∃ M : ℕ, 2 ≤ M ∧ 0 ≤ ratio M r ∧
      series q r (ratio M r) ≤ (1-loss r) * (1+ratio M r/r)^(q*r)

theorem finite_host [NeZero r] [NeZero q] (hr : 3 ≤ r) (hq : 30000 ≤ q)
    (hl : 2*r ≤ q) (ht : threshold r ≤ q) :
    ∃ m : ℕ, 0 < m ∧ ∃ H : Finset (Fin m) → Prop, 0 < homDensity r q H ∧
      homDensity r q H < vol (edge r H) ^ ((r:ℝ)*q+surplus r)

theorem lower_long (hr : 3 ≤ r) (hq : 30000 ≤ q)
    (hl : 2*r ≤ q) (hw : threshold r ≤ q) :
    (r:ℝ)*q + surplus r < sidExp r q

theorem lower_uniform (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q → (r:ℝ)*q + c < sidExp r q
```

* [`code` through `marginal`](PointerGap.lean#L66): a face $D$ gets a uniform label via a bijection between `Option D` and `Fin r`. The label of `none` means blank. The outcome space is a product of labels and coins on all subsets; unused coordinates are immaterial. The one-edge marginal `base r` on a fixed **set of size $r$** is $p_0=r^{-r}$. The mean edge density of a finite host instead includes collisions.
* [`seam`, `slots_injective`, `witness` and `cost`](PointerGap.lean#L220): retain one coordinate per shared face and all private ones. Successful placements are covered by demands indexed by allowed words. Only the upper direction of (7) is needed and proved. The exact tiling remark (Remark 4.2) and historical comparisons are not used.
* [`divisible`, `encode_inj`, `series_le` and `majorant`](PointerGap.lean#L601): encode an allowed word by the initial register and the jump count in each block. `hits` is the sum of the binomial terms at multiples of $r$; `mass` allows arbitrary profiles with divisible total.
* [`Shape.gap` and `three_gap`](PointerGap.lean#L973): the first $r+1$ terms for $r\ge4$ have surplus at least $1/4$; triples use seven terms for $1/20$. [`approx` to `choose_M`](PointerGap.lean#L1092) bound the contribution of blocks with several jumps. `threshold r` is $40e^{2r}r^3$; there are **also** the hypotheses $q\ge30000$ and $q\ge2r$.
* [`mean_edge` through `finite_host`](PointerGap.lean#L1203): repeated vertices are counted back in. Jensen and two union bounds yield a true finite simple host. `surplus r` is $\log(1-d_r/2)/\log(p_0/2)$, where $d_r=1/(40e^r)$.
* [`lower_long` through `sharp_additive`](PointerGap.lean#L1382): take a positive minimum over the finite initial range and combine with the long-range estimate. The cutoff in Lean may be larger than $Q_r$ to simplify rounding. No numeric value of the optimal lower constant is claimed.

## Replay

From the parent directory run `sha256sum -c SHA256SUMS` and then `MATHLIB_ROOT=/path/to/mathlib4 bash lean/check.sh`. See the [README](../README.md) for setup. The [script](check.sh) rebuilds the three project sources in an empty temporary directory and checks 12, 7 and 9 reports from `#print axioms` respectively, treating warnings as errors. The [recorded log](clean.log) includes the compiler version, dependency revisions, source hashes and axiom reports. Prebuilt Mathlib objects are used; this is not a rebuild of the standard library or Mathlib.

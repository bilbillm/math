# Lean proof map and exact theorem statements

Source: [TightCycles.lean](TightCycles.lean), 2,811 lines, SHA-256
`1fcfff6190994c71ecbb468a0f4a31e1343caa94cf48f6b31295b6925982c276`.
All names are in namespace `Tight`. The following are **declaration headers**, copied without proof bodies. As in the source, free indices `r q M` are implicit natural numbers unless bound explicitly. The alphabet `X : Type` in the counting estimates has instances `[Fintype X] [Nonempty X]`. No alphabet, kernel, density, or upper or lower estimate is an input to the final limit theorem.

## What is being counted?

* `Tuple r X` is `Fin r → X`. The positions of a cyclic word are `Pos q r = Fin q × Fin r`, indexed by block and register. The order advances the register first and wraps from the last register into the next block.
* `vol` is the average of a real indicator over the full finite type. There is no conditioning on injectivity. The power in `tight_cycle_pow` uses the trace `cycle E q`; `cycle_eq` (L1527) identifies it with the valid-word fraction for positive `q`.
* `valid` tests cuts of consecutive blocks, including both endpoint cuts. The final cut just repeats the next block. Register order matters for a non-symmetric relation. `valid_iff_hom` (L1593) proves the exact equivalence for an unordered host.
* A predicate `H : Finset X → Prop` is consulted only on sets of size `r`, because each edge must have distinct entries. This represents precisely an ordinary finite simple uniform host; it is not an edge-weighted or directed host. Its density is `vol (edge r H)`, i.e. $r!\,|E(H)|/|X|^r$, not $|E(H)|/\binom{|X|}{r}$.
* The supremum in `sidExp` ranges over exponents attained on finite hosts, not exponents making a desired assertion true. The type universe suffices since each finite vertex set can be represented by a finite ordinal. `box_cycle` and `exponent_bounded` (L2730–2761) handle boundedness even below the large-$q$ cutoff.

```lean
def av (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X
def ind (P : Prop) : ℝ := if P then 1 else 0
def vol (P : X → Prop) := av (fun x => ind (P x))

def cycSucc {q : ℕ} (i : Fin q) : Fin q :=
  if h : i.val+1 < q then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

/-- Every window of r letters is one of these cuts of consecutive r-blocks.
Register j always contains a letter from position j modulo r. -/
def valid (E : Tuple r X → Prop) (z : Fin q → Tuple r X) :=
  ∀ i : Fin q, ∀ t, t ≤ r → E (cut (direct r) t (z i) (z (cycSucc i)))

def edge (r : ℕ) (H : Finset X → Prop) (x : Tuple r X) : Prop :=
  Function.Injective x ∧ H (univ.image x)

def window (z : Fin q → Tuple r X) (i : Fin q) (j : Fin r) : Tuple r X :=
  fun a => if a.val < j.val then z (cycSucc i) a else z i a

/-- A label assignment in r-letter blocks, with every length-r cyclic
window mapped onto an edge. No global injectivity is required. -/
def IsHom (H : Finset X → Prop) (z : Fin q → Tuple r X) :=
  ∀ i : Fin q, ∀ j : Fin r, edge r H (window z i j)

def homDensity (r q : ℕ) (H : Finset X → Prop) :=
  vol (fun z : Fin q → Tuple r X => IsHom H z)

def Attained (r q : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (H : Finset X → Prop),
    0 < homDensity r q H ∧ homDensity r q H = vol (edge r H) ^ s

/-- Lee, Definition 1.2, over nonempty finite simple hosts. -/
def sidExp (r q : ℕ) := sSup {s : ℝ | Attained r q s}
```

## Ordered estimate, paper Theorem 1.2

The code also permits `r = 1` here. The integer budget divided by `M` is the exponent in (1). `Nat.sqrt` denotes the floor of the nonnegative square root.

```lean
def budget (r q M : ℕ) :=
  2^r * M + (M + 2^r) * (r * (q+2)) + ((2^r * r) * (2*M)) * M

def C (r : ℕ) := 8*r*2^r + 2*r + 2^r

-- L1493–1495
theorem tight_cycle_pow (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q) :
    vol E ^ budget r q M ≤ cycle E q ^ M

-- L1533–1535
theorem tight_cycle (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q) :
    vol E ^ ((budget r q M : ℝ)/M) ≤ vol (fun z : Fin q → Tuple r X => valid E z)

-- L1559–1560
theorem tight_cycle_sqrt (E : Tuple r X → Prop) (hr : 0 < r) (hq : 16 ≤ q) :
    vol E ^ (r*q + C r * Nat.sqrt q) ≤ vol (fun z : Fin q → Tuple r X => valid E z)
```

## Simple hosts, exponents and limits, paper Theorem 1.1

```lean
-- L1615–1616
theorem hypergraph_upper (H : Finset X → Prop) (hr : 0 < r) (hq : 16 ≤ q) :
    vol (edge r H) ^ (r*q + C r * Nat.sqrt q) ≤ homDensity r q H

-- L1620–1621
theorem lee_upper (H : Finset X → Prop) (hq : 16 ≤ q) :
    vol (edge 3 H) ^ (3*q + 206 * Nat.sqrt q) ≤ homDensity 3 q H

-- L1660–1661
theorem sidExp_upper (hr : 2 ≤ r) (hq : 16 ≤ q) :
    sidExp r q ≤ ((r*q + C r * Nat.sqrt q : ℕ) : ℝ)

-- L1682–1683
theorem sidExp_eps (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ q : ℕ, L ≤ q → sidExp r q ≤ (r + ε) * q

-- L1696–1697
theorem lee_61_upper {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ q : ℕ, L ≤ q → sidExp 3 q ≤ (3 + ε) * q
```

```lean
-- L2695–2697
theorem strict_host (hr : 3 ≤ r) (hq : 2 ≤ q) :
    ∃ N : ℕ, 0 < N ∧ ∃ H : Finset (Pos q r × Fin N) → Prop,
      0 < homDensity r q H ∧ homDensity r q H < vol (edge r H)^(r*q)

-- L2762–2763
theorem strict_sidExp (hr : 3 ≤ r) (hq : 2 ≤ q) :
    (r:ℝ)*q < sidExp r q

-- L2787–2788
theorem tight_limit (hr : 3 ≤ r) :
    Tendsto (fun q : ℕ => sidExp r q / q) atTop (𝓝 (r:ℝ))

-- L2803–2804
theorem lee_conjecture_6_1 :
    Tendsto (fun q : ℕ => sidExp 3 q / q) atTop (𝓝 (3:ℝ))
```

## Reading the proof

| Paper step | Lean names | Lines |
|---|---|---:|
| Line pruning and product boxes | `prune`, `thin_core`, `box_all` | 161–473 |
| Scans in both directions | `sweep_back`, `count_reverse`, `stage_reach` | 479–675 |
| Convolution, trace and cyclic words | `powK_add`, `powK_path`, `trace_powK` | 681–788 |
| Simultaneous growth | `waste_bound`, `joint_step`, `extend_close`, `access` | 795–1002 |
| Select a hub before the access length is known | `many_hubs`, `few_bad`, `choose_hub`, `hub_core` | 1009–1144 |
| Uniform bridge, interior path and closure | `bridge_lower`, `stay`, `trace_lower`, `weak_count` | 1153–1346 |
| Tensor powers and removal of constants | `valid_tensor`, `tensor_cycle`, `amplify`, `tight_cycle_pow` | 1355–1519 |
| Adjacent windows, forced pairing and tag permutation | `seg_near`, `Shared.whole`, `tag_ne_next`, `tag_bijective` | 1712–2243 |
| Sign cancellation and injective placements | `vanish_prod`, `full_negative`, `proper_zero`, `full_moment`, `probability` | 2251–2478 |
| Collisions, averaging and actual finite witness | `collision`, `mean_edge`, `mean_hom`, `signs_separate`, `strict_host` | 2486–2721 |
| Supremum and squeeze | `exponent_bounded`, `strict_sidExp`, `tight_limit`, `lee_conjecture_6_1` | 2730–2811 |

In `signs_separate` the sufficient finite-size condition is
$(n^2+nr^2)/m < n^{-n}2^{-n}$ with $n=rq$ and $m=nN$ for the equal tag classes. This uses a slightly looser collision error for the single-edge density than (7), sufficient by taking `N` large. The formal proof therefore does not need a random limiting object.

## Reproduction

Use [check.sh](check.sh) as described in the [README](../README.md). The included [clean.log](clean.log) records a source run on Linux with the eight dependency revisions, Lean version, input digest and twelve standard-axiom reports. The script uses an empty temporary directory for the local proof and prebuilt dependencies for Mathlib. It checks Git HEADs, not the provenance of a third party's cached binaries; start from trusted, clean dependencies. It also checks the declaration reports and treats compiler warnings as errors. A separate clean rerun was made during AI-assisted review. These checks concern the formal statements, not independent mathematical peer review or priority.

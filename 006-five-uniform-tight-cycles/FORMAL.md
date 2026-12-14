# Lean theorem map and finite transfer

The pinned release is leanprover/lean4:v4.36.0, commit [611c117](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). The only external import is `Init`. All declarations below are in `TightTuran.Five`.

## Exact endpoints

The domain `V : Type` need not be finite. A host is a predicate on ordered windows `Fin 5 → V`; `Symmetric H` means that legal windows remain legal under all permutations. In the ordinary theorem `SimpleHost H` requires distinct entries in each edge. A finite host is represented by such a predicate with a list of all its vertices without repetition. The estimates also apply to arbitrary sublists satisfying the indicated hypotheses. In particular there is no requirement of a distinguished order on the entire vertex set.

**Theorem 1, homomorphism statement**, [FiveHom.lean](formal/FiveHom.lean):

```lean
theorem direct_hom_free_bound {H : Host V} (hs : Symmetric H) {L : Nat}
    (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (h : ¬Hom H L (by omega))
    (l : List V) (hlst : 0 < l.length) :
    2000000000 * count5 H l ≤ 996652441 * (l.length : Int)^5
```

Here `Hom` is a function from the cyclic positions `Fin L` whose every consecutive five entries are legal. Repeated entries in the sampling list are allowed. `count5` counts all ordered legal results of five draws from that list, with replacement. Put $B=996652441/2000000000$. The inequality says that the ordered probability is at most $B$.

**Theorem 1, ordinary statement in effective finite form**, [FiveOrdinary.lean](formal/FiveOrdinary.lean):

```lean
theorem ordinary_bound {L t : Nat} (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (ht : 0 < t)
    {H : Host V} (hs : Symmetric H) (he : SimpleHost H) (h : ¬Emb H L (by omega))
    (l : List V) (hd : l.Nodup) (hn : threshold L t ≤ l.length) :
    2000000000*t*edges H l ≤ (996652441*t+2000000000)*falling5 l.length
```

`Emb` imposes injectivity on the entire cyclic word, not just on individual windows. For $N=$ `l.length`, `falling5 N` is $N(N-1)(N-2)(N-3)(N-4)$. The natural-number count `edges` is identified with the integer count `count5` by `edges_as_int`. On a simple symmetric host every unordered edge gives exactly $5!$ ordered entries. Canceling that common factor converts the result to the ordinary edge fraction bound $B+1/t$. The quantifiers are: for every admissible fixed $L$ and every positive integer $t$, a threshold independent of the host suffices. Hence the ordinary limsup is at most $B$. No formal definition of the real-valued Turán limit or formal proof of its standard existence is required here. Neither the cited construction in §1.1 nor sharpness is asserted in Lean.

## Proof map

* **§2.** [FiveWindows](formal/FiveWindows.lean) proves `hom_iff_closed`, `triangle`, and `four_closed`. [FiveTrees](formal/FiveTrees.lean) and the output of [genmark.py](formal/genmark.py) prove `exists_mark` from a dichotomy on the 1,024 five-slot exchange masks. The witnesses are 296 small cuts and 728 products of four exchanges with a five-cycle conjugacy. The proof need not invoke an abstract spanning-tree product theorem.
* **§3.** [FiveBits](formal/FiveBits.lean) implements the scores and a sound verifier. [FiveAugment](formal/FiveAugment.lean) proves that verified permutations of one-vertex extensions suffice for exhaustive graph coverage. [genfive.py](formal/genfive.py) writes 69 small modules of proof terms using these rules, culminating in `every_seven_point_graph`. [FiveBridge](formal/FiveBridge.lean) connects those masks to arbitrary host windows, including repeated sample values, and proves `seven_score`. A mask may be discharged by one impossible occupied mark, a relaxed score bound, or the full one-step score test. Each supplied hint is checked by the Lean kernel. The Python checker's exact counts of representatives and local choices are useful diagnostics, not axioms of this coverage proof.
* **§4.** [FiveSquares](formal/FiveSquares.lean) proves `conditional` by finite square identities. [FiveHom](formal/FiveHom.lean) reorders the seven draws and averages over all 21 complementary pairs, then applies the resulting inequality to an arbitrary symmetric host avoiding the prescribed homomorphism.
* **§5.** The manuscript uses twin duplication and a limit. The Lean proof below instead uses explicit boxes and finite summation. Both prove the required upper estimate; the two proofs are not line-by-line translations.

## Alternative proof of the ordinary transfer

Take $m=50t$, $c=10t m^L$. Write $b(L,c,0)=1$ and

$$
b(L,c,j+1)=\max\{4cL,\ b(L,2c(4c)^L,j)\}.
$$

The threshold is $\max\{60t,b(L,c,m)\}$. Its size is not intended to be practical.

1. [FiveBoxes](formal/FiveBoxes.lean), `dense_box`. A subset of the $m$-fold Cartesian power of an $N$-set, of density at least $1/c$, contains a box of $m$ factors of size $L$ if $N\ge b(L,c,m)$. At least a $1/(2c)$ fraction of the suffixes have at least $N/(2c)$ first-coordinate extensions. Greedily choosing $L$ different first coordinates loses a factor at most $4c$ per step among the surviving suffixes, as each still has at least $N/(4c)$ unused choices. Recurse on these suffixes. Different factors need not be disjoint.
2. [FivePatterns](formal/FivePatterns.lean), `pattern_sparse`. Fix a map of the $L$ cyclic positions to $m$ labels. If the pullback realizes this pattern on at least $1/c$ of the samples, apply the box lemma. For the $L$ positions greedily choose distinct vertices from their prescribed factors, even when several positions use the same label. A single legal edge uses five distinct labels by simplicity. Its five vertex choices can therefore be extended to one point of the box, separately for each edge. This gives the forbidden injective cycle.
3. [FiveSamples](formal/FiveSamples.lean), `sample_upper` and `sample_lower`. For a uniform sample of $m$ vertices with replacement, write $p_s$ for the ordered edge probability on its labels, and $p$ for that of the host. The union bound over the $m^L$ maps and the homomorphism theorem give $\mathbb E p_s\le B+m^L/c$. Testing only distinct labels yields $\mathbb E p_s\ge ((m-4)/m)^5 p$. The lower estimate uses the exact resampling identity `distinct_sample`.
4. [FiveOrdinary](formal/FiveOrdinary.lean). For $k\ge4$, $k^5-(k-4)^5\le20k^4$. Thus $p\le B+1/(10t)+20/m=B+1/(2t)$. Passing from $N^5$ to the falling factorial with $N\ge60t$ gives the stated $B+1/t$. All Lean inequalities are cleared of denominators.

## Replay boundary

`bash check.sh` runs the original Python certificate, generates source in an empty temporary directory and checks the 81 Lean source digests plus the dependency order. It then uses `lean -j1 -s65536 -o Module.olean Module.lean` for each module in that directory, with `LEAN_PATH=.`. Logical checks use kernel reduction and elementary proof terms. The verifier requires the 19 printed axiom reports to be contained in `propext`, `Classical.choice`, `Quot.sound`. There is no project axiom, hole, native evaluation oracle or precompiled project dependency. The source generators are included so that the proof is reproducible without checking generated tables into the repository.

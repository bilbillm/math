import FivePatterns

/-! Bound the edge mass in a random sample from both sides. -/
namespace TightTuran.Five
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {V α : Type}

abbrev Kernel5 (V : Type) := V → V → V → V → V → Nat

def num5 (l : List V) (f : Kernel5 V) : Nat :=
  mass l (fun a => mass l (fun b => mass l (fun c => mass l (fun d => mass l (fun e => f a b c d e)))))

noncomputable def edges (H : Host V) (l : List V) : Nat :=
  num5 l fun a b c d e => signal (H (asFive a b c d e))

theorem edges_as_int (H : Host V) (l : List V) : (edges H l : Int) = count5 H l := by
  have he : ∀ x, signal (H x) = (memEdge H x).toNat := by
    intro x
    by_cases h : H x <;> simp [signal,memEdge,h]
  simp only [edges,num5,he,mass_int,count5,integrate5]

theorem edges_trivial (H : Host V) (l : List V) : edges H l ≤ l.length^5 := by
  have h : edges H l ≤ num5 l (fun _ _ _ _ _ => 1) :=
    mass_mono (fun _ _ => mass_mono (fun _ _ => mass_mono (fun _ _ =>
      mass_mono (fun _ _ => mass_mono (fun _ _ => signal_bound _)))))
  apply Nat.le_trans h
  simp only [num5,mass_const]
  grind

theorem sample_pointwise {L : Nat} (hl : 100 ≤ L) (h5 : L%5 ≠ 0)
    {H : Host V} (hs : Symmetric H) {m : Nat} (hm : 0 < m) (w : Nat → V) :
    2000000000 * edges (induced H m w) (List.range m) ≤
    996652441*m^5 + 2000000000*m^5 *
      mass (cube (List.range m) 0 L) (fun φ => signal (Pattern H L φ w)) := by
  by_cases h : Hom (induced H m w) L (by omega)
  · obtain ⟨φ,hφ,hp⟩ := induced_pattern _ h
    have hsize := List.length_pos_of_mem (pick_mem.mpr ⟨hφ,hp⟩ :
      φ ∈ pick (cube (List.range m) 0 L) (fun φ => Pattern H L φ w))
    rw [pick_size] at hsize
    have ht := edges_trivial (induced H m w) (List.range m)
    rw [List.length_range] at ht
    exact Nat.le_trans (Nat.mul_le_mul_left _ ht)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hsize) (Nat.le_add_left _ _))
  · have hh := direct_hom_free_bound (induced_symm hs m w) hl h5 h
      (List.range m) (by simp [hm])
    rw [←edges_as_int,List.length_range,←Int.natCast_pow] at hh
    omega

theorem sample_upper {H : Host V} (hs : Symmetric H) (he : SimpleHost H) {L : Nat}
    (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (h : ¬Emb H L (by omega))
    (l : List V) (d : V) (hp : 0 < l.length) (hd : l.Nodup)
    {m : Nat} (hm : 0 < m) (c : Nat) (hn : boxSize L c m ≤ l.length) :
    c * (2000000000 * mass (cube l d m) (fun w => edges (induced H m w) (List.range m))) ≤
    l.length^m * m^5 * (996652441*c + 2000000000*m^L) := by
  let z := cube (List.range m) 0 L
  let r := cube l d m
  let f := fun φ w => signal (Pattern H L φ w)
  have hsm : c*mass r (fun w => mass z (fun φ => f φ w)) ≤ m^L*l.length^m := by
    rw [←mass_comm z r f,←mass_scale]
    have heq : m^L*l.length^m = mass z (fun _ => l.length^m) := by
      simp only [mass_const,z,cube_size,List.length_range]
    rw [heq]
    apply mass_mono
    intro φ hφ
    unfold f
    rw [←pick_size]
    exact Nat.le_of_lt (pattern_sparse he (by omega) h l d hp hd m c hn φ
      (fun i hi => List.mem_range.mp ((cube_mem.mp hφ).1 i hi)))
  have hpt := mass_mono (l:=r)
    (f:=fun w => 2000000000 * edges (induced H m w) (List.range m))
    (g:=fun w => 996652441*m^5 + 2000000000*m^5 * mass z (fun φ => f φ w))
    (fun w _ => sample_pointwise hl h5 hs hm w)
  rw [mass_scale,mass_add,mass_const,mass_scale] at hpt
  apply Nat.le_trans (Nat.mul_le_mul_left c hpt)
  have hr : r.length = l.length^m := cube_size _ _ _
  rw [hr,Nat.mul_add,Nat.mul_left_comm c (2000000000*m^5)]
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsm) _)
  grind

#print axioms sample_upper

def overwrite (i : Nat) (a : V) (w : Nat → V) : Nat → V :=
  fun j => if j = i then a else w j

def redraw (l : List V) (i : Nat) (f : (Nat → V) → Nat) (w : Nat → V) : Nat :=
  mass l (fun a => f (overwrite i a w))

theorem resample (l : List V) (d : V) {m i : Nat} (hi : i < m) (f : (Nat → V) → Nat) :
    l.length * mass (cube l d m) f = mass (cube l d m) (redraw l i f) := by
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    rw [mass_cube_succ,mass_cube_succ]
    cases i with
    | zero =>
      have he : ∀ a b (w : Nat → V), overwrite 0 b (pre a w) = pre b w := by
        intro a b w; funext j; cases j <;> simp [overwrite,pre]
      simp only [redraw,he,mass_const]
      rw [mass_comm l (cube l d m) (fun a w => f (pre a w))]
    | succ i =>
      have he : ∀ a b (w : Nat → V), overwrite (i+1) b (pre a w) = pre a (overwrite i b w) := by
        intro a b w; funext j; cases j <;> simp [overwrite,pre]
      rw [←mass_scale]
      apply mass_eq
      intro a _
      rw [ih (show i < m by omega) (fun w => f (pre a w))]
      simp only [redraw,he]
      rfl

theorem induced_edge (H : Host V) {m a b c d e : Nat}
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) (he : e < m) (w : Nat → V) :
    induced H m w (asFive a b c d e) = H (asFive (w a) (w b) (w c) (w d) (w e)) := by
  have hz : ∀ j, asFive a b c d e j < m := by
    intro j
    unfold asFive; split <;> assumption
  have eq : w ∘ asFive a b c d e = asFive (w a) (w b) (w c) (w d) (w e) := by
    funext i
    simp only [Function.comp_apply,asFive]; split <;> rfl
  exact propext (by rw [induced,eq]; exact and_iff_right hz)

theorem distinct_sample (H : Host V) (l : List V) (z : V) {m a b c d e : Nat}
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) (he : e < m)
    (h1 : b ∉ [a]) (h2 : c ∉ [a,b]) (h3 : d ∉ [a,b,c]) (h4 : e ∉ [a,b,c,d]) :
    l.length^5 * mass (cube l z m)
      (fun w => signal (induced H m w (asFive a b c d e))) =
      l.length^m * edges H l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h1 h2 h3 h4
  let f := fun w => signal (induced H m w (asFive a b c d e))
  have hr : ∀ w, redraw l a (redraw l b (redraw l c (redraw l d (redraw l e f)))) w = edges H l := by
    intro w
    simp [redraw,f,induced_edge H ha hb hc hd he,overwrite,
      Ne.symm h1,Ne.symm h2.1,Ne.symm h2.2,Ne.symm h3.1,Ne.symm h3.2.1,Ne.symm h3.2.2,
      Ne.symm h4.1,Ne.symm h4.2.1,Ne.symm h4.2.2.1,Ne.symm h4.2.2.2,
      edges,num5]
  have hh : l.length^5 * mass (cube l z m) f =
      mass (cube l z m) (redraw l a (redraw l b (redraw l c (redraw l d (redraw l e f))))) := by
    simp only [←resample l z ha,←resample l z hb,←resample l z hc,
      ←resample l z hd,←resample l z he]
    grind
  rw [show (fun w => signal (induced H m w (asFive a b c d e))) = f from rfl,hh,
    show redraw l a (redraw l b (redraw l c (redraw l d (redraw l e f)))) =
      (fun _ => edges H l) from funext hr,mass_const,cube_size]

#print axioms distinct_sample

theorem mass_fresh (l : List V) (hl : l.Nodup) (s : List V) (hs : s.length ≤ 4)
    {b : Nat} {f : V → Nat} (h : ∀ a ∈ l, a ∉ s → b ≤ f a) :
    (l.length-4)*b ≤ mass l f := by
  have ht := loss l s (fun _ => True) hl
  have he : pick l (fun _ => True) = l := by simp [pick]
  rw [he] at ht
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (show l.length-4 ≤
    (pick l (fun a => a ∉ s ∧ True)).length by omega))
    (mass_push l _ (fun a ha he => h a ha he.1))

theorem five_distinct_mass (l : List V) (hl : l.Nodup) (f : Kernel5 V) (b : Nat)
    (h : ∀ a ∈ l, ∀ b' ∈ l, ∀ c ∈ l, ∀ d ∈ l, ∀ e ∈ l,
      b' ∉ [a] → c ∉ [a,b'] → d ∉ [a,b',c] → e ∉ [a,b',c,d] → b ≤ f a b' c d e) :
    (l.length-4)^5*b ≤ num5 l f := by
  rw [show (l.length-4)^5*b =
    (l.length-4)*((l.length-4)*((l.length-4)*((l.length-4)*((l.length-4)*b)))) by grind]
  apply mass_fresh l hl [] (by simp)
  intro a ha _
  apply mass_fresh l hl [a] (by simp)
  intro b' hb h1
  apply mass_fresh l hl [a,b'] (by simp)
  intro c hc h2
  apply mass_fresh l hl [a,b',c] (by simp)
  intro d hd h3
  apply mass_fresh l hl [a,b',c,d] (by simp)
  intro e he h4
  exact h a ha b' hb c hc d hd e he h1 h2 h3 h4

theorem num5_comm (l : List V) (r : List α) (f : α → Kernel5 V) :
    mass r (fun w => num5 l (f w)) =
      num5 l (fun a b c d e => mass r (fun w => f w a b c d e)) := by
  unfold num5
  rw [mass_comm r l]
  apply mass_eq; intro a _
  rw [mass_comm r l]
  apply mass_eq; intro b _
  rw [mass_comm r l]
  apply mass_eq; intro c _
  rw [mass_comm r l]
  apply mass_eq; intro d _
  rw [mass_comm r l]

theorem sample_lower (H : Host V) (l : List V) (z : V) (m : Nat) :
    (m-4)^5 * (l.length^m * edges H l) ≤
    l.length^5 * mass (cube l z m) (fun w => edges (induced H m w) (List.range m)) := by
  let f := fun w a b c d e => signal (induced H m w (asFive a b c d e))
  let z' := cube l z m
  let g := fun a b c d e => l.length^5 * mass z' (fun w => f w a b c d e)
  have hm := five_distinct_mass (List.range m) List.nodup_range g
    (l.length^m * edges H l) (by
      intro a ha b hb c hc d hd e he h1 h2 h3 h4
      exact Nat.le_of_eq (distinct_sample H l z (List.mem_range.mp ha) (List.mem_range.mp hb)
        (List.mem_range.mp hc) (List.mem_range.mp hd) (List.mem_range.mp he) h1 h2 h3 h4).symm)
  rw [List.length_range] at hm
  apply Nat.le_trans hm
  change num5 (List.range m) g ≤ l.length^5 * mass z' (fun w => num5 (List.range m) (f w))
  rw [num5_comm]
  simp only [g,num5,mass_scale,Nat.le_refl]

#print axioms sample_lower

end TightTuran.Five

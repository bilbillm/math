import FiveSamples

/-!
An effective ordinary (injective-copy) result.
The threshold is chosen for elementary verification, not for numerical use.
-/

namespace TightTuran.Five

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {V : Type}

/-- Number of ordered distinct five-tuples on N points. -/
def falling5 (N : Nat) := N*(N-1)*(N-2)*(N-3)*(N-4)

theorem falling_low (N : Nat) : (N-4)^5 ≤ falling5 N := by
  have h0 : N-4 ≤ N := by omega
  have h1 : N-4 ≤ N-1 := by omega
  have h2 : N-4 ≤ N-2 := by omega
  have h3 : N-4 ≤ N-3 := by omega
  simp only [falling5,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3)

theorem collision_cost {m : Nat} (hm : 4 ≤ m) :
    m^5 ≤ (m-4)^5 + 20*m^4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  calc
    _ ≤ (4+a)^5 + (160*a^3+1280*a^2+3840*a+4096) := Nat.le_add_right _ _
    _ = _ := by grind

theorem clear_sample {N m c E S P : Nat} (hn : 0 < N)
    (hlow : (m-4)^5*(N^m*E) ≤ N^5*S)
    (hup : c*(2000000000*S) ≤ N^m*m^5*(996652441*c + 2000000000*P)) :
    c*2000000000*(m-4)^5*E ≤ N^5*m^5*(996652441*c + 2000000000*P) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N^m from Nat.pow_pos hn)
  calc
    _ = c*2000000000*((m-4)^5*(N^m*E)) := by grind
    _ ≤ c*2000000000*(N^5*S) := Nat.mul_le_mul_left _ hlow
    _ = N^5*(c*(2000000000*S)) := by grind
    _ ≤ N^5*(N^m*m^5*(996652441*c + 2000000000*P)) := Nat.mul_le_mul_left _ hup
    _ = _ := by grind

theorem simplify_sample {N m c E P t : Nat} (ht : 0 < t) (hp : 0 < P)
    (hm : m = 50*t) (hc : c = 10*t*P)
    (htriv : E ≤ N^5)
    (h : c*2000000000*(m-4)^5*E ≤ N^5*m^5*(996652441*c + 2000000000*P)) :
    2000000000*t*E ≤ (996652441*t+1000000000)*N^5 := by
  have hcost := collision_cost (show 4 ≤ m by omega)
  have hm' : 0 < m := by omega
  have hc' : 0 < c := by rw [hc]; exact Nat.mul_pos (by omega) hp
  have hcost' : m^5*E ≤ (m-4)^5*E + 20*m^4*N^5 := by
    apply Nat.le_trans (Nat.mul_le_mul_right E hcost)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ htriv) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hc' (show 0 < m^5 from Nat.pow_pos hm'))
  calc
    _ = (c*2000000000*t)*(m^5*E) := by grind
    _ ≤ (c*2000000000*t)*((m-4)^5*E + 20*m^4*N^5) := Nat.mul_le_mul_left _ hcost'
    _ = t*(c*2000000000*(m-4)^5*E) + (c*2000000000*t)*(20*m^4*N^5) := by grind
    _ ≤ t*(N^5*m^5*(996652441*c + 2000000000*P)) + (c*2000000000*t)*(20*m^4*N^5) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = _ := by rw [hc,hm]; grind

theorem normalize_sample {N E t : Nat} (ht : 0 < t) (hn : 60*t ≤ N)
    (h : 2000000000*t*E ≤ (996652441*t+1000000000)*N^5) :
    2000000000*t*E ≤ (996652441*t+2000000000)*falling5 N := by
  let b := 996652441*t+2000000000
  have hb : b*20 ≤ 1000000000*N := by unfold b; omega
  have he : b*(20*N^4) ≤ 1000000000*N^5 := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hb) (Nat.le_of_eq (by grind))
  have hh : b*N^5 ≤ b*falling5 N + 1000000000*N^5 := by
    apply Nat.le_trans (Nat.mul_le_mul_left b (collision_cost (show 4 ≤ N by omega)))
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (falling_low N)) he
  have h' : b*N^5 = (996652441*t+1000000000)*N^5 + 1000000000*N^5 := by unfold b; grind
  change 2000000000*t*E ≤ b*falling5 N
  omega

/-- A primitive-recursive witness to 'all sufficiently large N'. -/
def threshold (L t : Nat) : Nat :=
  let m := 50*t
  max (60*t) (boxSize L (10*t*m^L) m)

/-- For any prescribed t > 0 and lengths L ≥ 100 not divisible by five,
the ordinary edge density is at most 996652441/2000000000 + 1/t
in all sufficiently large simple symmetric hosts with no injective C_L. -/
theorem ordinary_bound {L t : Nat} (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (ht : 0 < t)
    {H : Host V} (hs : Symmetric H) (he : SimpleHost H) (h : ¬Emb H L (by omega))
    (l : List V) (hd : l.Nodup) (hn : threshold L t ≤ l.length) :
    2000000000*t*edges H l ≤ (996652441*t+2000000000)*falling5 l.length := by
  let m := 50*t
  let c := 10*t*m^L
  have hm : 0 < m := by unfold m; omega
  have hN : 60*t ≤ l.length ∧ boxSize L c m ≤ l.length := Nat.max_le.mp hn
  have hp : 0 < l.length := by omega
  obtain ⟨d,_⟩ := List.exists_mem_of_length_pos hp
  have hlow := sample_lower H l d m
  have hup := sample_upper hs he hl h5 h l d hp hd hm c hN.2
  apply normalize_sample ht hN.1
  exact simplify_sample ht (Nat.pow_pos hm) rfl rfl (edges_trivial H l) (clear_sample hp hlow hup)

#print axioms ordinary_bound

end TightTuran.Five


import RFStep

/-! # Isolating terms at ramified places -/
noncomputable section
namespace LongJump.RF
open Polynomial IntermediateField Place
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {x u v : V} {a b c : ℂ} {j k l : ℤ} {m : ℕ}

def pt (a : ℂ) : Place := ⟨t,a,by rw [dt];exact one_ne_zero⟩
@[simp] lemma pt_s (a : ℂ) : (pt a).s=t := rfl
@[simp] lemma pt_a (a : ℂ) : (pt a).a=a := rfl
@[simp] lemma pt_D (a : ℂ) : (pt a).D=diff := by rw [Place.D,pt_s,dt,inv_one,one_smul]
@[simp] lemma pt_z (a : ℂ) : (pt a).z=t-cc a := rfl

lemma poly_at (a : ℂ) (p : ℂ[X]) : (pt a).Germ (poly p) (p.eval a) := by
  simpa only [pt_s,pt_a,t,RatFunc.aeval_X_left_eq_algebraMap] using Germ.ae (pt a) p

lemma poly_order (a : ℂ) {p : ℂ[X]} (hp : p ≠ 0) :
    (pt a).Exact (p.rootMultiplicity a:ℤ) (poly p) := by
  simpa only [pt_s,pt_a,t,RatFunc.aeval_X_left_eq_algebraMap] using ae_order (pt a) hp

def Primitive (s : V) : Prop := ℂ⟮s⟯=⊤

lemma t_primitive : Primitive t := RatFunc.adjoin_X
lemma inv_primitive {s : V} (hs : Primitive s) : Primitive s⁻¹ := by
  apply top_unique
  change (⊤ : IntermediateField ℂ V) ≤ ℂ⟮s⁻¹⟯
  rw [← (show ℂ⟮s⟯=⊤ from hs)]
  refine IntermediateField.adjoin_le_iff.mpr ?_
  exact Set.singleton_subset_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self ℂ s⁻¹))

lemma has_order (P : Place) (hs : Primitive P.s) (hu : u ≠ 0) :
    ∃ k, P.Exact k u := by
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff ℂ u (α:=P.s)).mp
    (by rw [show ℂ⟮P.s⟯=⊤ from hs];trivial)
  have hp : p ≠ 0 := by intro h;simp [h] at hu
  have hq : q ≠ 0 := by intro h;simp [h] at hu
  exact ⟨_,(P.ae_order hp).div (P.ae_order hq)⟩

lemma shift_order (hx : (pt a).Germ x b) (hd : (pt a).Exact (m:ℤ) (diff x)) :
    (pt a).Exact ((m+1:ℕ):ℤ) (x-cc b) := by
  have hd' : diff (x-cc b) = diff x := by rw [map_sub,Derivation.map_algebraMap,sub_zero]
  have hn : x-cc b ≠ 0 := by intro h;apply hd.nz;rw [← hd',h,map_zero]
  obtain ⟨k,hk⟩ := has_order (pt a) t_primitive hn
  have hz : (pt a).Lead 0 (x-cc b) 0 := lead_zero.mpr (by
    simpa using hx.sub (Germ.const (pt a) b))
  have hk' : k ≠ 0 := by intro h;exact hk.no_more hz.rise (by omega)
  have h := hk.deriv hk'
  rw [pt_D,hd'] at h
  have he := h.eq hd
  rwa [show ((m+1:ℕ):ℤ)=k by omega]

lemma reg_at (hx : (pt a).Germ x b) (h : u ∈ Reg x) : (pt a).Ge 0 u := by
  obtain ⟨p,rfl⟩ := reg_iff.mp h
  exact (lead_zero.mpr (hx.aeval_at p)).ge

structure Site (x : V) (a : ℂ) (m : ℕ) : Prop where
  hx : ∃ b, b ≠ 0 ∧ (pt a).Germ x b
  hd : (pt a).Exact (m:ℤ) (diff x)

namespace Site

lemma eh (hs : Site x a m) : (pt a).Exact (-(m:ℤ)) (x/diff x) := by
  obtain ⟨b,hb,hx⟩ := hs.hx
  simpa using ((lead_zero.mpr hx).exact_ hb).div hs.hd

lemma step (hs : Site x a m) (hu : (pt a).Ge k u) :
    (pt a).Ge (k-(m+1:ℕ)) (E x u) := by
  have he := hs.eh.ge.mul hu.deriv
  rw [pt_D,show -(m:ℤ)+(k-1)=k-(m+1:ℕ) by omega] at he
  exact he

lemma step' (hs : Site x a m) (hu : (pt a).Exact k u) (hk : k ≠ 0) :
    (pt a).Exact (k-(m+1:ℕ)) (E x u) := by
  have he := hs.eh.mul (hu.deriv hk)
  rw [pt_D,show -(m:ℤ)+(k-1)=k-(m+1:ℕ) by omega] at he
  exact he

lemma iter (hs : Site x a m) (hu : (pt a).Ge k u) (n : ℕ) :
    (pt a).Ge (k-(n:ℤ)*(m+1:ℕ)) ((E x)^[n] u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact hs.step ih

lemma iter' (hs : Site x a m) (hu : (pt a).Exact k u)
    (hk : ∀ n : ℕ, k-(n:ℤ)*(m+1:ℕ) ≠ 0) (n : ℕ) :
    (pt a).Exact (k-(n:ℤ)*(m+1:ℕ)) ((E x)^[n] u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact hs.step' ih (hk n)

lemma op_ge (hs : Site x a m) (hu : (pt a).Ge k u)
    {p : ℂ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    (pt a).Ge (k-(n:ℤ)*(m+1:ℕ)) (op x p u) := by
  rw [op_range x u (Nat.lt_succ_of_le h)]
  apply Ge.sum
  intro i hi
  have hi' : (i:ℤ) ≤ n := by have := Finset.mem_range.mp hi;omega
  exact ((hs.iter hu i).const_mul _).mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hi' (by positivity)) _)

lemma op_exact (hs : Site x a m) (hu : (pt a).Exact k u)
    (hk : ∀ n : ℕ, k-(n:ℤ)*(m+1:ℕ) ≠ 0)
    {p : ℂ[X]} (hp : p ≠ 0) :
    (pt a).Exact (k-(p.natDegree:ℤ)*(m+1:ℕ)) (op x p u) := by
  rw [op_range x u (Nat.lt_succ_self p.natDegree),Finset.sum_range_succ,add_comm (G:=V)]
  have hl := (hs.iter' hu hk p.natDegree).const_mul (show p.coeff p.natDegree ≠ 0 by
    rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
  refine hl.add (l:=k-(p.natDegree:ℤ)*(m+1:ℕ)+1) (Ge.sum ?_) (by omega)
  intro i hi
  have hi' : (i:ℤ) < p.natDegree := by have := Finset.mem_range.mp hi;omega
  have hlt := mul_lt_mul_of_pos_right hi' (show (0:ℤ) < (m+1:ℕ) by omega)
  exact ((hs.iter hu.ge i).const_mul _).mono (by omega)

lemma op_reg (hs : Site x a 0) (hu : (pt a).Ge 0 u) (p : ℂ[X]) :
    (pt a).Ge 0 (op x p u) := by
  rw [op_supp]
  have h (i : ℕ) : (pt a).Ge 0 ((E x)^[i] u) := by
    induction i with
    | zero => exact hu
    | succ i ih =>
      rw [Function.iterate_succ_apply',E_apply]
      have he := hs.eh.ge.mul ih.deriv_zero
      simpa only [pt_D,Nat.cast_zero,neg_zero,add_zero] using he
  exact Ge.sum (fun i _ => (h i).const_mul _)

lemma reg (hs : Site x a m) (h : u ∈ Reg x) : (pt a).Ge 0 u := by
  obtain ⟨_,_,hx⟩ := hs.hx
  exact reg_at hx h
end Site

#print axioms Site.op_exact
end LongJump.RF

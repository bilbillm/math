import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Algebraic obstruction in the five-sphere example.
Only the pointwise polynomial identities and non-membership in the ordinary
polynomial sums-of-squares cone are addressed here. -/
noncomputable section
namespace LocalLimits.Hidden
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192


open Polynomial

/-- The homogeneous coefficient forced by a vanishing lower jet of a sum
of squares. No degree cap on the univariate factors is required. -/
theorem square_leading (p : Polynomial ℝ) (k : ℕ)
    (vanish : ∀ j, j < k → p.coeff j = 0) :
    (p^2).coeff (k+k) = (p.coeff k)^2 := by
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * p.coeff j)]
  rw [Finset.sum_eq_single k]
  · rw [show k+k-k = k by omega,sq]
  · intro j hmem hj
    have hjr := Finset.mem_range.mp hmem
    by_cases jk : j<k
    · rw [vanish j jk,zero_mul]
    rw [vanish _ (show k+k-j<k by omega),mul_zero]
  intro h
  exact (h (Finset.mem_range.mpr (by omega))).elim

theorem squares_low {ι : Type} [Fintype ι] (p : ι → Polynomial ℝ)
    (k : ℕ) (h : ∀ i, i<k → (∑ a, (p a)^2).coeff (i+i) = 0) :
    ∀ i, i<k → ∀ a, (p a).coeff i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi a
    have hh := h i hi
    rw [finsetSum_coeff] at hh
    have eq (b : ι) : ((p b)^2).coeff (i+i) = ((p b).coeff i)^2 :=
      square_leading _ _ (fun j hj => ih j hj (by omega) b)
    simp_rw [eq] at hh
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => sq_nonneg ((p b).coeff i))).mp hh a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ha

theorem extract_squares {ι : Type} [Fintype ι] (p : ι → Polynomial ℝ)
    (k : ℕ) (c : ℝ)
    (h : ∀ t : ℝ, ∑ a, ((p a).eval t)^2 = c*t^(k+k)) :
    ∑ a, ((p a).coeff k)^2 = c := by
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective
  have hp : ∑ a, (p a)^2 = C c * X^(k+k) := by
    apply Polynomial.funext
    intro t
    simp only [eval_finsetSum,eval_pow,eval_mul,eval_C,eval_X]
    exact h t
  have hl (i : ℕ) (hi : i<k) : (∑ a, (p a)^2).coeff (i+i) = 0 := by
    rw [hp,coeff_C_mul,coeff_X_pow]
    split <;> first | omega | ring
  have ht := congrArg (fun q : Polynomial ℝ => q.coeff (k+k)) hp
  change (∑ a, (p a)^2).coeff (k+k) = (C c * X^(k+k)).coeff (k+k) at ht
  have eq (a : ι) : ((p a)^2).coeff (k+k) = ((p a).coeff k)^2 :=
    square_leading _ _ (fun i hi => squares_low p k hl i hi a)
  simpa only [finsetSum_coeff,eq,coeff_C_mul,coeff_X_pow,ite_true,mul_one] using ht

#print axioms extract_squares

abbrev Vec := Fin 4 → ℝ
abbrev Form := Vec → ℝ

def IsLin (p : Form) : Prop :=
  ∃ a b c d : ℝ, ∀ y, p y = a*y 0+b*y 1+c*y 2+d*y 3

def IsQuad (p : Form) : Prop :=
  ∃ a b c d e f g h i j : ℝ, ∀ y,
    p y = a*(y 0)^2+b*(y 1)^2+c*(y 2)^2+d*(y 3)^2+
      e*y 0*y 1+f*y 2*y 3+g*y 0*y 2+h*y 1*y 3+i*y 0*y 3+j*y 1*y 2

theorem IsLin.add {p q : Form} (hp : IsLin p) (hq : IsLin q) :
    IsLin (fun y => p y + q y) := by
  obtain ⟨a,b,c,d,hp⟩ := hp
  obtain ⟨e,f,g,h,hq⟩ := hq
  exact ⟨a+e,b+f,c+g,d+h,by intro y;simp only [hp,hq];ring⟩

theorem IsQuad.add {p q : Form} (hp : IsQuad p) (hq : IsQuad q) :
    IsQuad (fun y => p y + q y) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,hp⟩ := hp
  obtain ⟨a',b',c',d',e',f',g',h',i',j',hq⟩ := hq
  exact ⟨a+a',b+b',c+c',d+d',e+e',f+f',g+g',h+h',i+i',j+j',by intro y;simp only [hp,hq];ring⟩

theorem IsLin.coord (a : ℝ) (i : Fin 4) : IsLin (fun y => a*y i) := by
  fin_cases i
  · exact ⟨a,0,0,0,by intro y;simp⟩
  · exact ⟨0,a,0,0,by intro y;simp⟩
  · exact ⟨0,0,a,0,by intro y;simp⟩
  · exact ⟨0,0,0,a,by intro y;simp⟩

theorem IsLin.mul_coord {p : Form} (hp : IsLin p) (i : Fin 4) :
    IsQuad (fun y => p y * y i) := by
  obtain ⟨a,b,c,d,hp⟩ := hp
  fin_cases i
  · exact ⟨a,0,0,0,b,0,c,0,d,0,by intro y;simp [hp];ring⟩
  · exact ⟨0,b,0,0,a,0,0,d,0,c,by intro y;simp [hp];ring⟩
  · exact ⟨0,0,c,0,0,d,a,0,0,b,by intro y;simp [hp];ring⟩
  · exact ⟨0,0,0,d,0,c,0,b,a,0,by intro y;simp [hp];ring⟩

abbrev Poly := MvPolynomial (Fin 4) ℝ

/-- Polynomial along a ray, characterized pointwise. -/
def Ray (p : Poly) (r : Vec → Polynomial ℝ) :=
  ∀ y t, (r y).eval t = MvPolynomial.eval (fun i => t * y i) p

theorem ray (p : Poly) :
    ∃ r, Ray p r ∧ (∃ a, ∀ y, (r y).coeff 0 = a) ∧
      IsLin (fun y => (r y).coeff 1) ∧ IsQuad (fun y => (r y).coeff 2) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨fun _ => C c,by intro y t; simp,⟨c,by simp⟩,?_,?_⟩
    · exact ⟨0,0,0,0,by intro y;simp⟩
    exact ⟨0,0,0,0,0,0,0,0,0,0,by intro y;simp⟩
  | add p q hp hq =>
    obtain ⟨r,hr,⟨a,ha⟩,r₁,r₂⟩ := hp
    obtain ⟨s,hs,⟨b,hb⟩,s₁,s₂⟩ := hq
    refine ⟨fun y => r y + s y,by intro y t;simp [hr y t,hs y t],
      ⟨a+b,by intro y;simp [ha,hb]⟩,?_,?_⟩
    · simpa only [coeff_add] using r₁.add s₁
    simpa only [coeff_add] using r₂.add s₂
  | mul_X p i hp =>
    obtain ⟨r,hr,⟨a,ha⟩,r₁,_⟩ := hp
    refine ⟨fun y => r y * C (y i) * X,?_,⟨0,by intro y;simp⟩,?_,?_⟩
    · intro y t; simp [hr y t]; ring
    · simpa only [coeff_mul_X,coeff_mul_C,ha] using IsLin.coord a i
    simpa only [show 2=1+1 by rfl,coeff_mul_X,coeff_mul_C] using r₁.mul_coord i

#print axioms ray

/-- Values at 24 fixed vectors realize four times the separating functional.
No symbolic coefficient extractor or external numerical computation is trusted. -/
def point (a b c d : ℝ) : Vec :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def ell4 (f : Form) : ℝ :=
    -44 * f (point 1 0 0 0)
    + 232 * f (point 0 1 0 0)
    + 232 * f (point 0 0 1 0)
    + 232 * f (point 0 0 0 1)
    + 8 * f (point 1 (-1) 0 0)
    + 8 * f (point 1 1 0 0)
    + 8 * f (point 1 0 (-1) 0)
    + 8 * f (point 1 0 1 0)
    + 8 * f (point 1 0 0 (-1))
    + 8 * f (point 1 0 0 1)
    + 2 * f (point 0 1 (-1) 0)
    + 2 * f (point 0 1 1 0)
    + 2 * f (point 0 1 0 (-1))
    + 2 * f (point 0 1 0 1)
    + 2 * f (point 0 0 1 (-1))
    + 2 * f (point 0 0 1 1)
    - 1 * f (point 1 (-1) (-1) (-1))
    + 1 * f (point 1 (-1) (-1) 1)
    + 1 * f (point 1 (-1) 1 (-1))
    - 1 * f (point 1 (-1) 1 1)
    + 1 * f (point 1 1 (-1) (-1))
    - 1 * f (point 1 1 (-1) 1)
    - 1 * f (point 1 1 1 (-1))
    + 1 * f (point 1 1 1 1)

theorem ell4_sum {ι : Type} [Fintype ι] (f : ι → Form) :
    ell4 (fun y => ∑ i, f i y) = ∑ i, ell4 (f i) := by
  simp only [ell4,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem ell4_pos {p : Form} (h : IsQuad p) : 0 ≤ ell4 (fun y => p y ^ 2) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,hp⟩ := h
  have eq : ell4 (fun y => p y ^ 2) =
    4 * ((a+4*(b+c+d))^2 + 18*(b^2+c^2+d^2) +
      15*((b-c)^2+(b-d)^2+(c-d)^2)+(2*e+f)^2+(2*g+h)^2+(2*i+j)^2) := by
    norm_num [ell4,hp,point]
    ring
  rw [eq]
  positivity

def q (y : Vec) := (y 0)^2 + (y 1)^2 + (y 2)^2 + (y 3)^2

def CL (y : Vec) :=
  (y 0)^4+(y 1)^2*(y 2)^2+(y 2)^2*(y 3)^2+(y 3)^2*(y 1)^2 -
     4*y 0*y 1*y 2*y 3

def pert (y : Vec) := CL y + q y ^ 2 / 64

theorem ell4_pert : ell4 pert = -33/16 := by
  norm_num [ell4,pert,CL,q,point]

#print axioms ell4_pos
#print axioms ell4_pert

theorem not_quadratic_sos {ι : Type} [Fintype ι] (p : ι → Form)
    (hp : ∀ i, IsQuad (p i)) (h : ∀ y, ∑ i, p i y ^ 2 = pert y) : False := by
  have hx := ell4_sum (fun i y => p i y ^ 2)
  simp only [h,ell4_pert] at hx
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => ell4_pos (hp i))
  linarith only [hx,hn]

/-- Non-membership against polynomial factors of *any* degree.
Equality is tested as an identity of functions on all of real four-space. -/
theorem not_polynomial_sos {ι : Type} [Fintype ι] (p : ι → Poly)
    (h : ∀ y, ∑ i, (MvPolynomial.eval y (p i)) ^ 2 = pert y) : False := by
  choose r hr hc hl hq using fun i => ray (p i)
  apply not_quadratic_sos (fun i y => (r i y).coeff 2) hq
  intro y
  apply extract_squares (fun i => r i y) 2 (pert y)
  intro t
  simp only [fun i => hr i y t,h]
  unfold pert CL q
  ring

#print axioms not_quadratic_sos
#print axioms not_polynomial_sos

theorem CL_nonneg (y : Vec) : 0 ≤ CL y := by
  have am (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      4*a*b*c*d ≤ a^4+b^2*c^2+c^2*d^2+d^2*b^2 := by
    have eq : a^4+b^2*c^2+c^2*d^2+d^2*b^2 -4*a*b*c*d =
        (a^2-b*c)^2+((c-b)*d)^2+2*b*c*(a-d)^2 := by ring
    rw [←sub_nonneg,eq]
    positivity
  have ha := am |y 0| |y 1| |y 2| |y 3| (abs_nonneg _) (abs_nonneg _)
  have hh := le_abs_self (y 0*y 1*y 2*y 3)
  rw [show |y 0|^4 = (y 0)^4 by rw [←abs_pow,abs_of_nonneg (by positivity)]] at ha
  simp only [sq_abs] at ha
  simp only [abs_mul] at hh
  unfold CL
  linarith only [ha,hh]

theorem q_nonneg (y : Vec) : 0 ≤ q y := by unfold q; positivity

theorem q_zero (y : Vec) : q y = 0 ↔ y = 0 := by
  constructor
  · intro h
    unfold q at h
    have a := sq_nonneg (y 0)
    have b := sq_nonneg (y 1)
    have c := sq_nonneg (y 2)
    have d := sq_nonneg (y 3)
    funext i
    change y i = 0
    apply sq_eq_zero_iff.mp
    fin_cases i
    · change (y 0)^2 = 0; linarith
    · change (y 1)^2 = 0; linarith
    · change (y 2)^2 = 0; linarith
    · change (y 3)^2 = 0; linarith
  rintro rfl
  simp [q]

theorem pert_nonneg (y : Vec) : 0 ≤ pert y :=
  add_nonneg (CL_nonneg _) (by positivity)

theorem pert_zero (y : Vec) : pert y = 0 ↔ y = 0 := by
  constructor
  · intro hx
    have h := CL_nonneg y
    unfold pert at hx
    exact (q_zero y).mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (q y)]))
  rintro rfl
  simp [pert,CL,q]

def hidden (x : ℝ) (y : Vec) := (x-q y)^2 + pert y
def onSphere (x : ℝ) (y : Vec) (z : ℝ) := x^2 + q y + z^2 = 1

theorem poles (x : ℝ) (y : Vec) (z : ℝ) (hs : onSphere x y z) :
    hidden x y = 0 ↔ x = 0 ∧ y = 0 ∧ (z = 1 ∨ z = -1) := by
  constructor
  · intro h
    unfold hidden at h
    have hy : y = 0 := (pert_zero y).mp (by linarith [pert_nonneg y,sq_nonneg (x-q y)])
    have hq := (q_zero y).mpr hy
    have hp := (pert_zero y).mpr hy
    rw [hq,hp,sub_zero,add_zero] at h
    refine ⟨sq_eq_zero_iff.mp h,hy,?_⟩
    have : (z-1)*(z+1)=0 := by unfold onSphere at hs;linarith
    rcases mul_eq_zero.mp this with hz|hz <;> [left;right] <;> linarith
  rintro ⟨rfl,rfl,_⟩
  simp [hidden,pert,CL,q]

theorem hidden_on_kernel (y : Vec) :
    hidden 0 y =
      2*(y 0*y 1-y 2*y 3)^2 + 2*((y 0)^2)^2 +
      ((y 1)^2)^2+((y 2)^2)^2+((y 3)^2)^2+
      2*(y 0*y 2)^2+2*(y 0*y 3)^2+3*(y 1*y 2)^2+
      (y 2*y 3)^2+3*(y 1*y 3)^2+(q y/8)^2 := by
  unfold hidden pert CL q
  ring

theorem hidden_on_valley (y : Vec) : hidden (q y) y = pert y := by simp [hidden]

theorem normal_completion (x A : ℝ) (y : Vec) :
    A*(x^2+q y)^2-(q y)^2 = A*x^4+2*A*x^2*q y+(A-1)*(q y)^2 := by ring

#print axioms CL_nonneg
#print axioms pert_zero
#print axioms poles
#print axioms hidden_on_kernel
#print axioms hidden_on_valley
#print axioms normal_completion

/-- Finite-sum predicate on ordinary polynomial factors. -/
def SOS (F : Form) : Prop :=
  ∃ (ι : Type) (m : Fintype ι), letI := m
    ∃ p : ι → Poly, ∀ y, ∑ i, (MvPolynomial.eval y (p i)) ^ 2 = F y

theorem SOS.square (p : Poly) :
    SOS (fun y => (MvPolynomial.eval y p)^2) := by
  exact ⟨Unit,inferInstance,fun _ => p,by simp⟩

theorem SOS.add {F G : Form} (f : SOS F) (g : SOS G) : SOS (fun y => F y + G y) := by
  obtain ⟨ι,m,p,hp⟩ := f
  obtain ⟨κ,n,r,hr⟩ := g
  let _ := m
  let _ := n
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim p r,?_⟩
  intro y
  simp [Fintype.sum_sum_type,hp,hr]

theorem restricted_sos : SOS (hidden 0) := by
  let a : Poly := MvPolynomial.X 0
  let b : Poly := MvPolynomial.X 1
  let c : Poly := MvPolynomial.X 2
  let d : Poly := MvPolynomial.X 3
  let L := a*b-c*d
  let Q := MvPolynomial.C ((1:ℝ)/8)*(a^2+b^2+c^2+d^2)
  have S := (((((((((SOS.square L).add (SOS.square L)).add
    ((SOS.square (a^2)).add (SOS.square (a^2)))).add
    (((SOS.square (b^2)).add (SOS.square (c^2))).add (SOS.square (d^2)))).add
    ((SOS.square (a*c)).add (SOS.square (a*c)))).add
    ((SOS.square (a*d)).add (SOS.square (a*d)))).add
    (((SOS.square (b*c)).add (SOS.square (b*c))).add (SOS.square (b*c)))).add
    (SOS.square (c*d))).add (((SOS.square (b*d)).add (SOS.square (b*d))).add
    (SOS.square (b*d)))).add (SOS.square Q)
  convert S using 1
  funext y
  simp [hidden_on_kernel,L,Q,a,b,c,d,q]
  ring

theorem exposed_not_sos : ¬SOS (fun y => hidden (q y) y) := by
  rintro ⟨ι,m,p,hp⟩
  let _ := m
  exact not_polynomial_sos p (by simpa only [hidden_on_valley] using hp)

#print axioms restricted_sos
#print axioms exposed_not_sos

end LocalLimits.Hidden

module

public import SignBudget.AsymCircuit
public import SignBudget.FourLower

@[expose] public section

/-!
# A sufficient condition for a real four-product circuit

We use the normal form of Nima Sahraneshinsamani. For a monic
degree-sixteen polynomial, the first scalar equation is the vanishing
of the order-nine coefficient of the formal square root. Opposite
signs of the second equation at two positive values imply realizability.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

open Set Polynomial
noncomputable section
namespace SignBudget.Four

def topEquation (v : ℕ → ℝ) :=
  obstruction 1 (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)

def m7 (v : ℕ → ℝ) := v 15/2
def m6 (v : ℕ → ℝ) := (v 14-m7 v^2)/2
def m5 (v : ℕ → ℝ) := (v 13-2*m7 v*m6 v)/2
def m4 (v : ℕ → ℝ) := (v 12-2*m7 v*m5 v-m6 v^2)/2
def m3 (v : ℕ → ℝ) := (v 11-2*m7 v*m4 v-2*m6 v*m5 v)/2
def m2 (v : ℕ → ℝ) := (v 10-2*m7 v*m3 v-2*m6 v*m4 v-m5 v^2)/2
def m1 (v : ℕ → ℝ) := (v 9-2*m7 v*m2 v-2*m6 v*m3 v-2*m5 v*m4 v)/2
def m0 (v : ℕ → ℝ) := (v 8-2*m7 v*m1 v-2*m6 v*m2 v-2*m5 v*m3 v-m4 v^2)/2

def error6 (v : ℕ → ℝ) (k : ℝ) := v 6 - 2*m6 v*(m0 v+k/2) - 2*m5 v*m1 v -
  2*m4 v*m2 v - m3 v^2
def error5 (v : ℕ → ℝ) (k : ℝ) := v 5 - 2*m5 v*(m0 v+k/2) - 2*m4 v*m1 v -
  2*m3 v*m2 v
def error4 (v : ℕ → ℝ) (k : ℝ) := v 4 - 2*m4 v*(m0 v+k/2) - 2*m3 v*m1 v - m2 v^2
def error3 (v : ℕ → ℝ) (k : ℝ) := v 3 - 2*m3 v*(m0 v+k/2) - 2*m2 v*m1 v
def error2 (v : ℕ → ℝ) (k : ℝ) := v 2 - 2*m2 v*(m0 v+k/2) - m1 v^2
def error1 (v : ℕ → ℝ) (k : ℝ) := v 1 - 2*m1 v*(m0 v+k/2)
def error0 (v : ℕ → ℝ) (k : ℝ) := v 0 - (m0 v+k/2)^2

def adjust2 (v : ℕ → ℝ) (k : ℝ) := -error6 v k-(m7 v/2)^2*k
def adjust1 (v : ℕ → ℝ) (k : ℝ) := -error5 v k-(m7 v/2)*adjust2 v k
def bottomEquation (v : ℕ → ℝ) (k : ℝ) :=
  4*k*((m7 v/2)*(error4 v k+(m7 v/2)*adjust1 v k)-error3 v k)+
    (m7 v/2)*(adjust2 v k)^2 - 2*adjust2 v k*adjust1 v k

theorem topEquation_continuous : Continuous topEquation := by
  unfold topEquation obstruction
  fun_prop

@[fun_prop] theorem m7_continuous : Continuous m7 := by unfold m7;fun_prop
@[fun_prop] theorem m6_continuous : Continuous m6 := by unfold m6;fun_prop
@[fun_prop] theorem m5_continuous : Continuous m5 := by unfold m5;fun_prop
@[fun_prop] theorem m4_continuous : Continuous m4 := by unfold m4;fun_prop
@[fun_prop] theorem m3_continuous : Continuous m3 := by unfold m3;fun_prop
@[fun_prop] theorem m2_continuous : Continuous m2 := by unfold m2;fun_prop
@[fun_prop] theorem m1_continuous : Continuous m1 := by unfold m1;fun_prop
@[fun_prop] theorem m0_continuous : Continuous m0 := by unfold m0;fun_prop

theorem bottomEquation_continuous (k : ℝ) : Continuous (fun v => bottomEquation v k) := by
  unfold bottomEquation adjust1 adjust2 error3 error4 error5 error6
  fun_prop

theorem bottom_continuous (v : ℕ → ℝ) : Continuous (bottomEquation v) := by
  unfold bottomEquation adjust1 adjust2 error3 error4 error5 error6
  fun_prop

theorem seventh_coefficient (v : ℕ → ℝ) (ht : topEquation v = 0) :
    v 7 = 2*m7 v*m0 v+2*m6 v*m1 v+2*m5 v*m2 v+2*m4 v*m3 v := by
  unfold topEquation obstruction at ht
  unfold m0 m1 m2 m3 m4 m5 m6 m7
  linear_combination ht / 32768

theorem realize_monic (v : ℕ → ℝ) (h16 : v 16 = 1) (ht : topEquation v = 0)
    (h₁ : bottomEquation v 1 < 0) (h₂ : 0 < bottomEquation v 4) :
    ∃ P : Poly, Feasible 4 P ∧
      ∀ x : ℝ, P.eval x = ∑ j ∈ Finset.range 17, v j * x^j := by
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 4)
    (bottom_continuous v).continuousOn (show (0:ℝ) ∈ Icc (bottomEquation v 1)
      (bottomEquation v 4) from ⟨h₁.le,h₂.le⟩)
  obtain ⟨P,hP,hm⟩ := Asymmetric.realize (m7 v/2) (m6 v) (m5 v) (m4 v)
    (m3 v) (m2 v) (m1 v) (m0 v+k/2) k (adjust2 v k) (adjust1 v k)
    (error4 v k) (error3 v k) (error2 v k) (error1 v k) (error0 v k)
    (zero_lt_one.trans_le hk.1) he
  refine ⟨P,hP,?_⟩
  intro x
  rw [hm]
  norm_num [Finset.sum_range_succ,h16]
  unfold Asymmetric.oct Asymmetric.residual adjust1 adjust2 error6 error5
    error4 error3 error2 error1 error0
  have h15 : v 15 = 2*m7 v := by unfold m7;ring
  have h14 : v 14 = 2*m6 v+m7 v^2 := by unfold m6;ring
  have h13 : v 13 = 2*m5 v+2*m7 v*m6 v := by unfold m5;ring
  have h12 : v 12 = 2*m4 v+2*m7 v*m5 v+m6 v^2 := by unfold m4;ring
  have h11 : v 11 = 2*m3 v+2*m7 v*m4 v+2*m6 v*m5 v := by unfold m3;ring
  have h10 : v 10 = 2*m2 v+2*m7 v*m3 v+2*m6 v*m4 v+m5 v^2 := by unfold m2;ring
  have h9 : v 9 = 2*m1 v+2*m7 v*m2 v+2*m6 v*m3 v+2*m5 v*m4 v := by unfold m1;ring
  have h8 : v 8 = 2*m0 v+2*m7 v*m1 v+2*m6 v*m2 v+2*m5 v*m3 v+m4 v^2 := by unfold m0;ring
  rw [h15,h14,h13,h12,h11,h10,h9,h8,seventh_coefficient v ht]
  ring

def normalizeAt (a : ℝ) (P : Poly) (i : ℕ) : ℝ := P.coeff i / a

theorem obstructionAt_normalized {P : Poly} {a : ℝ} (ha : 0 < a) (h : P.coeff 16 = a) :
    obstructionAt P = a^9 * topEquation (normalizeAt a P) := by
  unfold obstructionAt topEquation obstruction normalizeAt
  rw [h]
  field_simp

theorem optimal_program {P : Poly} {a : ℝ} (ha : 0 < a)
    (hd : P.natDegree ≤ 16) (h16 : P.coeff 16 = a)
    (ht : obstructionAt P = 0)
    (h₁ : bottomEquation (normalizeAt a P) 1 < 0)
    (h₂ : 0 < bottomEquation (normalizeAt a P) 4) :
    Feasible 4 P := by
  have hv : normalizeAt a P 16 = 1 := by rw [normalizeAt,h16,div_self ha.ne']
  rw [obstructionAt_normalized ha h16] at ht
  obtain ⟨Q,hQ,he⟩ := realize_monic _ hv ((mul_eq_zero.mp ht).resolve_left
    (by positivity)) h₁ h₂
  have heq : P = C a*Q := by
    apply Polynomial.funext
    intro x
    rw [eval_eq_sum_range' (show P.natDegree < 17 by omega),eval_mul,eval_C,he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [normalizeAt,←mul_assoc,mul_div_cancel₀ _ ha.ne']
  obtain ⟨V,hV,h⟩ := hQ
  rw [heq]
  exact ⟨V,hV,scale a h⟩

end SignBudget.Four

module

public import TR03.Comparison
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

omit [Fintype ι] [DecidableEq ι] in
theorem outer_psd (x : ι → ℝ) : (vecMulVec x x).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star x

def q (H : Sq ι) (x : ι → ℝ) : ℝ := x ⬝ᵥ (H *ᵥ x)

omit [DecidableEq ι] in
theorem q_nn (h : A.PosDef) (x : ι → ℝ) : 0 ≤ q A x := by
  simpa only [q,star_trivial] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq ι] in
theorem q_two (h : A.PosDef) (x : ι → ℝ) :
    q (A*A) x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [q,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_pd h]

omit [DecidableEq ι] in
theorem q_two_nn (h : A.PosDef) (x : ι → ℝ) :
    0 ≤ q (A*A) x := by
  rw [q_two h,dotProduct]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem update_prod (h : A.PosDef) (x : ι → ℝ) {s u : ℝ}
    (hc : u + (s + s * u * q A⁻¹ x) = 0) :
    (A + s • vecMulVec x x) *
      (A⁻¹ + u • vecMulVec (A⁻¹ *ᵥ x) (A⁻¹ *ᵥ x)) = 1 := by
  have he := mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h.det_pos.ne')
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,he,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,mul_vecMulVec,mulVec_mulVec,he,
    one_mulVec,vecMulVec_mul,← mulVec_transpose,transpose_pd h.inv,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul,smul_smul,
    ← add_smul,add_assoc,← add_smul]
  unfold q at hc
  rw [hc,zero_smul,add_zero]

theorem update_trace (h : A.PosDef) (x : ι → ℝ) {s u : ℝ}
    (hc : u + (s + s * u * q A⁻¹ x) = 0) :
    ((A + s • vecMulVec x x)⁻¹).trace =
    (A⁻¹).trace + u * q (A⁻¹*A⁻¹) x := by
  rw [inv_eq_right_inv (update_prod h x hc),trace_add,trace_smul,trace_vecMulVec,
    q_two h.inv,smul_eq_mul]


theorem lower_update (h : A.PosDef) (x : ι → ℝ) {z t : ℝ} (hz : 0 < z) (ht : 0 < t)
    (hc : t ≤ q (A⁻¹*A⁻¹) x / z - q A⁻¹ x) :
    (A + t⁻¹ • vecMulVec x x).PosDef ∧
    ((A + t⁻¹ • vecMulVec x x)⁻¹).trace ≤ (A⁻¹).trace - z := by
  have hp : 0 < t + q A⁻¹ x := add_pos_of_pos_of_nonneg ht (q_nn h.inv x)
  have he : -(t + q A⁻¹ x)⁻¹ + (t⁻¹ + t⁻¹ * (-(t + q A⁻¹ x)⁻¹) * q A⁻¹ x) = 0 := by
    field_simp
    ring
  refine ⟨h.add_posSemidef ((outer_psd x).smul (inv_pos.mpr ht).le),?_⟩
  rw [update_trace h x he]
  have hh := (le_div_iff₀ hz).mp (le_sub_iff_add_le.mp hc)
  have hi : z ≤ q (A⁻¹*A⁻¹) x / (t+q A⁻¹ x) := (le_div_iff₀ hp).mpr
    (by rwa [mul_comm])
  rw [div_eq_mul_inv,mul_comm] at hi
  linarith

theorem upper_update (h : A.PosDef) (x : ι → ℝ) {z t : ℝ} (hz : 0 < z)
    (hc : q (A⁻¹*A⁻¹) x / z + q A⁻¹ x < t) :
    (A - t⁻¹ • vecMulVec x x).PosDef ∧
    ((A - t⁻¹ • vecMulVec x x)⁻¹).trace ≤ (A⁻¹).trace + z := by
  have hh := lt_sub_iff_add_lt.mpr hc
  have hp : 0 < t - q A⁻¹ x := lt_of_le_of_lt (div_nonneg (q_two_nn h.inv x) hz.le) hh
  have ht : 0 < t := by linarith [q_nn h.inv x]
  have he : (t - q A⁻¹ x)⁻¹ + (-t⁻¹ + -t⁻¹ * (t - q A⁻¹ x)⁻¹ * q A⁻¹ x) = 0 := by
    field_simp
    ring
  rw [sub_eq_add_neg,← neg_smul,update_trace h x he]
  constructor
  · have hpd := h.inv.add_posSemidef ((outer_psd (A⁻¹ *ᵥ x)).smul (inv_pos.mpr hp).le)
    rw [← inv_eq_left_inv (update_prod h x he)]
    exact hpd.inv
  · apply add_le_add_right
    rw [← div_eq_inv_mul,div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ hz).mp hh).le


omit [DecidableEq ν] in
theorem split_q {X : Matrix ν ι ℝ} (h : Xᵀ * X = 1) (C : Sq ι) :
    ∑ i, q C (X i) = C.trace := by
  have he (i : ν) : q C (X i) = (X * (C * Xᵀ)) i i := by
    simp only [q,dotProduct,mulVec,Matrix.mul_apply,transpose_apply]
  simp_rw [he]
  change (X * (C * Xᵀ)).trace = _
  rw [← Matrix.mul_assoc,trace_mul_cycle,h,Matrix.one_mul]

end TR03.Dual

module

public import TR03.Quadrature
public import TR03.Packing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Removing a direction from the range of a real projection.
Denominators are cleared before taking fourth moments. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Angle
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {S : Finset ι} {r d j : ℕ}

def drop (P : Sq ι) (z : ι → ℝ) := P - (quad P z)⁻¹ • vecMulVec (P *ᵥ z) (P *ᵥ z)

omit [DecidableEq ι] in
theorem quad_eq (hp : Projection P) (z : ι → ℝ) :
    quad P z = (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
  rw [quad,dotProduct_mulVec (P *ᵥ z) P,← mulVec_transpose,hp.symm,mulVec_mulVec,hp.idem,
    dotProduct_comm]

omit [DecidableEq ι] in
theorem project_drop (hp : Projection P) (z : ι → ℝ) (hz : quad P z ≠ 0) :
    Projection (drop P z) ∧ (drop P z).trace = P.trace - 1 := by
  have hq : 0 < quad P z :=
    lt_of_le_of_ne (by rw [quad_eq hp]; exact sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hz)
  let a := (Real.sqrt (quad P z))⁻¹ • (P *ᵥ z)
  have ha : a ⬝ᵥ a = 1 := by
    unfold a
    rw [dotProduct_smul,smul_dotProduct,← quad_eq hp,smul_eq_mul,smul_eq_mul,← mul_assoc,
      ← sq,inv_pow,Real.sq_sqrt hq.le,inv_mul_cancel₀ hz]
  have hb : P *ᵥ a = a := by unfold a; rw [mulVec_smul,mulVec_mulVec,hp.idem]
  have he : drop P z = P - vecMulVec a a := by
    unfold drop a
    rw [smul_vecMulVec,vecMulVec_smul,smul_smul,← sq,inv_pow,Real.sq_sqrt hq.le]
  rw [he]
  exact ⟨(hp.peel a ha hb).1,(hp.peel a ha hb).2.1⟩

theorem det_drop {A : Sq ι} (ha : A.det ≠ 0) (u : ι → ℝ) (a : ℝ) :
    (A - a • vecMulVec u u).det = A.det * (1 - a * (u ⬝ᵥ (A⁻¹ *ᵥ u))) := by
  let V := replicateCol Unit u
  let W := replicateRow Unit u
  have he : A - a • vecMulVec u u = A + ((-a) • V) * W := by
    rw [Matrix.smul_mul,neg_smul,sub_eq_add_neg,vecMulVec_eq Unit]
  rw [he,det_add_mul _ _ (isUnit_iff_ne_zero.mpr ha),det_unique (n := Unit),Matrix.add_apply,
    Matrix.one_apply_eq,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc,
    Matrix.mul_apply]
  have hf : ∑ i, W default i * (A⁻¹ * V) i default = u ⬝ᵥ (A⁻¹ *ᵥ u) := by
    simp [Matrix.mul_apply,W,V,dotProduct,mulVec]
  rw [hf]
  ring

theorem drop_singular (hp : Projection P) (z : ι → ℝ) (hz : quad P z ≠ 0)
    (hs : minor P S = 0) : minor (drop P z) S = 0 := by
  by_contra hn
  have hd := (project_drop hp z hz).1
  have hi : (principal (drop P z) S).PosDef :=
    (principal_psd hd.psd S).posDef_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have hq : 0 ≤ quad P z := by rw [quad_eq hp]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hb : (P-drop P z).PosSemidef := by
    rw [drop,sub_sub_cancel]
    exact PosSemidef.smul (by simpa only [star_trivial] using
      posSemidef_vecMulVec_self_star (P *ᵥ z)) (inv_nonneg.mpr hq)
  have hc := hi.add_posSemidef (principal_psd hb S)
  have he : principal (drop P z) S + principal (P-drop P z) S = principal P S := by
    ext
    exact add_sub_cancel _ _
  rw [he] at hc
  exact hc.det_pos.ne' hs


theorem drop_minor (hp : Projection P) (z : ι → ℝ) (S : Finset ι) :
    quad P z * minor (drop P z) S = minor P S * quad (residual P S) z := by
  by_cases hz : quad P z = 0
  · have hv : P *ᵥ z = 0 := dotProduct_self_eq_zero.mp ((quad_eq hp z).symm.trans hz)
    rw [hz,zero_mul,quad,residual_eq,sub_mulVec]
    simp only [← mulVec_mulVec,hv,mulVec_zero,sub_zero,dotProduct_zero,mul_zero]
  by_cases hs : minor P S = 0
  · rw [drop_singular hp z hz hs,hs,mul_zero,zero_mul]
  let u := (inc S)ᵀ *ᵥ (P *ᵥ z)
  have hu : u = (P *ᵥ z) ᵥ* inc S := mulVec_transpose _ _
  have ht : principal (drop P z) S = principal P S - (quad P z)⁻¹ • vecMulVec u u := by
    rw [← sandwich,drop,Matrix.mul_sub,Matrix.sub_mul,sandwich,Matrix.mul_smul,Matrix.smul_mul,
      mul_vecMulVec,vecMulVec_mul,← hu]
  have hf : quad (residual P S) z = quad P z - (u ⬝ᵥ (principal P S)⁻¹ *ᵥ u) := by
    rw [quad,residual_eq,sub_mulVec,dotProduct_sub,quad,← mulVec_mulVec,← mulVec_mulVec,
      dotProduct_mulVec z (P*inc S),← mulVec_transpose,transpose_mul,hp.symm,
      ← mulVec_mulVec]
  rw [minor,ht,det_drop hs,hf,minor]
  field_simp


theorem drop_rule_minor (hp : Projection P) (S : Finset ι) :
    rule (fun z => quad P z ^ 2 * minor (drop P z) S ^ 2) =
    (minor P S)^2 * (count ι * ((P.trace-S.card) * (P.trace-S.card+2))) := by
  have he (z : ι → ℝ) :
      quad P z ^ 2 * minor (drop P z) S ^ 2 = (minor P S)^2 * quad (residual P S) z ^ 2 := by
    rw [← mul_pow,drop_minor hp,mul_pow]
  simp_rw [he,rule_mul]
  by_cases h : minor P S = 0
  · simp [h]
  rw [rule_quad (Cof.residual_data hp h).1,Cof.residual_trace hp h]

theorem drop_rule_layer (hp : Projection P) (j : ℕ) :
    rule (fun z => quad P z ^ 2 * layer j (drop P z)) =
    layer j P * (count ι * ((P.trace-j) * (P.trace-j+2))) := by
  unfold layer
  simp_rw [mul_sum,rule_sum,drop_rule_minor hp]
  rw [sum_mul]
  exact sum_congr rfl fun S h => by rw [(mem_powersetCard.mp h).2]

end TR03.Angle

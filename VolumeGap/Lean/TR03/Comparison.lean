module

public import TR03.Weighted
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Comparison with a singular precision. No inverse of a singular
principal block is used as an estimate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P H : Sq ι} {m : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_pd (h : P.PosDef) : Pᵀ = P := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

theorem inv_anti (hp : P.PosDef) (hh : H.PosDef) (hd : (H - P).PosSemidef) :
    (P⁻¹ - H⁻¹).PosSemidef := by
  have h₁ := hp.posSemidef.conjTranspose_mul_mul_same (H⁻¹ - P⁻¹)
  have h₂ := hd.conjTranspose_mul_mul_same H⁻¹
  rw [conjTranspose_eq_transpose_of_trivial,transpose_sub,transpose_pd hh.inv,
    transpose_pd hp.inv] at h₁
  rw [conjTranspose_eq_transpose_of_trivial,transpose_pd hh.inv] at h₂
  have hp' := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hh' := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have he : (H⁻¹ - P⁻¹) * P * (H⁻¹ - P⁻¹) + H⁻¹ * (H-P) * H⁻¹ = P⁻¹ - H⁻¹ := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      Matrix.mul_assoc H⁻¹ P P⁻¹,mul_nonsing_inv _ hp',nonsing_inv_mul _ hp',
      Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_sub H⁻¹ H P,
      Matrix.sub_mul,nonsing_inv_mul _ hh',Matrix.one_mul]
    abel
  exact he ▸ h₁.add h₂

omit [Fintype ι] in
theorem invTrace_anti (hh : H.PosDef) (hd : (H-P).PosSemidef) (I : Finset ι)
    (hp : (principal P I).PosDef) : invTrace H I ≤ invTrace P I := by
  have hu := (inv_anti hp (pos_principal hh I) (principal_psd hd I)).trace_nonneg
  rwa [trace_sub,sub_nonneg] at hu

theorem dominated_mixed (hp : P.PosSemidef) (hh : H.PosDef) (hd : (H-P).PosSemidef)
    (c : ℝ) (hc : ∀ I : Pick ι m, c ≤ invTrace H I.val) : c * layer m P ≤ mixed m P := by
  rw [layer,mixed,mul_sum]
  refine sum_le_sum fun I hI => ?_
  by_cases hz : minor P I = 0
  · rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
  have hu : (principal P I).PosDef := (principal_psd hp I).posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))
  have hc' : c ≤ invTrace P I := (hc ⟨I,(mem_powersetCard.mp hI).2⟩).trans
    (invTrace_anti hh hd I hu)
  have he : minor P I * invTrace P I = ∑ i ∈ I, minor P (I.erase i) := by
    have hu' := hu.det_pos.ne'
    rw [minor,invTrace,Matrix.trace,mul_sum,← sum_attach I]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ hu',one_mul,principal_cofactor]
    rfl
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hc' (sq_nonneg (minor P I))]

theorem gram_order {a b : ι → ℝ} (hab : ∀ i, b i ≤ a i) (V : Ortho ι) :
    (gram a V - gram b V).PosSemidef := by
  have hx : (diagonal fun i => a i - b i).PosSemidef :=
    PosSemidef.diagonal fun i => sub_nonneg.mpr (hab i)
  rw [← diagonal_sub] at hx
  simpa only [gram,conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul]
    using hx.conjTranspose_mul_mul_same V.val

end TR03

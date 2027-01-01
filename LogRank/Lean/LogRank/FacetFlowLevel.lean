module

public import LogRank.FacetFlowRead
public import LogRank.FacetFlowToll

/-! Lower bounds on the leading singular value under inverse cost control. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {Q : Matrix Z (H × L) ℝ} {C W : Matrix H H ℝ} {D R : Matrix L L ℝ}
    {x : H → ℝ} {y : L → ℝ} {z : Z → ℝ}

theorem read_op (hw : Cᵀ * W = 1) (hr : Dᵀ * R = 1)
    (hx : test W x ≤ 4) (hy : test R y ≤ 4) (ha : 0 ≤ a)
    (hs : s / 2 ≤ z ⬝ᵥ Q *ᵥ tens x y) (hop : opLE (C * board Q z * Dᵀ) a) :
    s ≤ 8 * a := by
  rw [tilted_read hw hr] at hs
  have h := (Angle.cs (W *ᵥ x) ((C * board Q z * Dᵀ) *ᵥ (R *ᵥ y))).trans
    (mul_le_mul (show (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ 4 from hx)
      ((hop _).trans (mul_le_mul_of_nonneg_left hy (sq_nonneg a))) (Angle.nn _) (by norm_num))
  by_contra! hn
  have hh : 4*a < (W *ᵥ x) ⬝ᵥ (C * board Q z * Dᵀ) *ᵥ (R *ᵥ y) := by linarith
  nlinarith only [h,pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0)]

theorem large_op (hk : 100 ≤ k) (hlo : 1 / k^1202 ≤ s)
    (hw : Cᵀ * W = 1) (hr : Dᵀ * R = 1) (hx : test W x ≤ 4) (hy : test R y ≤ 4)
    (hs : s / 2 ≤ z ⬝ᵥ Q *ᵥ tens x y) :
    ¬ opLE (C * board Q z * Dᵀ) ((k^1206)⁻¹) := by
  have hp : 0 < k := by linarith
  intro hop
  have hcut : 8 * k^1202 < k^1206 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : 8 < k) (by positivity))
      (boost (by linarith) le_rfl (by decide))
  have h := hlo.trans (read_op hw hr hx hy (by positivity) hs hop)
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
  exact hcut.not_ge h

end LogRank.FacetFlow

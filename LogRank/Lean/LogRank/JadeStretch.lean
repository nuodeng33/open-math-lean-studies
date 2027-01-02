module

public import LogRank.JadeParallel

/-! A pair with distinct entries can be coalesced while increasing the squared length of the total sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Compression Square
open Fold (size size_nn size_sq ray ray_le ray_unit)
variable {I : Type} [Fintype I] {x y z v : I → ℝ} {M c : ℝ} {q : (I → ℝ) → ℝ}


theorem offset (z : I → ℝ) (hv : en v = 1) (a : ℝ) :
    en (z + a • v) = en z + a * (z ⬝ᵥ v + v ⬝ᵥ z) + a^2 := by
  unfold en at *
  rw [add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,hv]
  simp only [smul_eq_mul]
  ring

theorem stretch (z : I → ℝ) (hv : en v = 1) (hc : 0 ≤ c) (hl : c < 2) :
    en (z + c • v) < en (z + v + v) ∨ en (z + c • v) < en (z + (-v) + (-v)) := by
  rw [add_assoc z v,add_assoc z (-v),← two_smul ℝ v,← two_smul ℝ (-v),
    smul_neg,← neg_smul,offset z hv,offset z hv,offset z hv]
  have h : c^2 < 2^2 := pow_lt_pow_left₀ hl hc (by decide)
  rcases le_total 0 (z ⬝ᵥ v + v ⬝ᵥ z) with he|he
  · left
    linarith only [h,mul_le_mul_of_nonneg_right hl.le he]
  right
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos hc he,he]

theorem recover_ray (hc : ∀ (a : ℝ) v, q (a • v) = a^2*q v)
    (hb : ∀ v, en v ≤ 1 → |q v| ≤ M) (h : |q x| = en x*M) (hx : 0 < en x) :
    en (ray x) = 1 ∧ |q (ray x)| = M := by
  have hs : 0 < size x := Real.sqrt_pos.mpr hx
  exact ⟨ray_unit x hs,mul_left_cancel₀ hx.ne' ((quad_bound hc hb x).1.symm.trans h)⟩

end LogRank.Jade

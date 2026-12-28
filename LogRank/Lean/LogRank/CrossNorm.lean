module

public import LogRank.CrossTerms

/-! Contractions under transposition and nonnegative scalar prices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


theorem test_mul (M : Matrix H L ℝ) (a : ℝ) (v : L → ℝ) :
    test M (a • v) = a^2 * test M v := by
  rw [test,test,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem test_scale (M : Matrix H L ℝ) (a : ℝ) (v : L → ℝ) :
    test (a • M) v = a^2 * test M v := by
  rw [test,test,smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem Contractive.trans {M : Matrix H L ℝ} (h : Contractive M) : Contractive Mᵀ := by
  intro v
  let w := Mᵀ *ᵥ v
  have hh := (Angle.cs v (M *ᵥ w)).trans
    (mul_le_mul_of_nonneg_left (h w) (Angle.nn _))
  rw [dotProduct_mulVec,← mulVec_transpose] at hh
  change (w ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) at hh
  change w ⬝ᵥ w ≤ _
  rcases (Angle.nn w).eq_or_lt with he|he
  · exact he.symm.trans_le (Angle.nn _)
  rw [sq] at hh
  exact le_of_mul_le_mul_right hh he

theorem opLE.normalize {M : Matrix H L ℝ} (h : opLE M t) (ht : 0 < t) :
    Contractive (t⁻¹ • M) := by
  intro v
  rw [test_scale,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht)]
  exact h v

theorem test_cov (M : Matrix H L ℝ) (v : L → ℝ) :
    test M v = v ⬝ᵥ (Mᵀ * M) *ᵥ v := by
  rw [test,← mulVec_mulVec,dotProduct_mulVec v Mᵀ,← mulVec_transpose,transpose_transpose]

theorem test_nonneg (M : Matrix H L ℝ) (v : L → ℝ) : 0 ≤ test M v := Angle.nn _

theorem threshold_fail {M : Matrix H L ℝ} (h : ¬opLE M t) :
    Nonempty L := by
  by_contra! he
  apply h
  intro v
  rw [test_cov]
  simp [dotProduct]

end LogRank.Moment

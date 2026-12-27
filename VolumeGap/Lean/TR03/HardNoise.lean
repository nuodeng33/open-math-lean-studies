module

public import TR03.HardClip
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The price of an approximate right inverse under independent mixing. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α] {F D : Sq α}
  {Y : Matrix ι κ ℝ} {δ : ℝ}

def noise (F : Sq α) (X : Matrix α ι ℝ) : ℝ := (Xᵀ * F * X).trace

omit [DecidableEq α] [DecidableEq ι] in
theorem noise_nonneg (hf : F.PosSemidef) (X : Matrix α ι ℝ) : 0 ≤ noise F X :=
  (psd_pull hf X).trace_nonneg

omit [DecidableEq α] [DecidableEq ι] in
theorem noise_mono (h : (D-F).PosSemidef) (X : Matrix α ι ℝ) : noise F X ≤ noise D X := by
  have ht := (psd_pull h X).trace_nonneg
  rwa [Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_nonneg] at ht

omit [DecidableEq α] [DecidableEq ι] in
theorem noise_drop (hf : F.PosSemidef) (A X : Matrix α ι ℝ) (hx : F*X = 0) :
    noise F (A+X) = noise F A := by
  have ht := congrArg Matrix.transpose hx
  rw [transpose_mul,show Fᵀ = F from by simpa only [conjTranspose_eq_transpose_of_trivial]
    using hf.isHermitian.eq,transpose_zero] at ht
  rw [noise,noise,transpose_add,Matrix.add_mul,ht,add_zero,Matrix.mul_assoc,Matrix.mul_add,
    hx,add_zero,Matrix.mul_assoc]

omit [DecidableEq α] in
theorem noise_fit (hf : F.PosSemidef) (A : Matrix α ι ℝ) (C : Sq ι)
    (he : ((1-C)ᵀ * (1-C)).trace ≤ 1 / 4) :
    noise F A ≤ 4 * noise F (A*C) := by
  have ht := trace_pos_prod (psd_pull hf A) (fit_cap _ he)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,smul_eq_mul,
    ← Matrix.mul_assoc,trace_mul_cycle] at ht
  unfold noise
  rw [transpose_mul]
  simp only [Matrix.mul_assoc] at ht ⊢
  linarith only [ht]

omit [DecidableEq κ] in
theorem noise_test (hf : F.PosSemidef) (Z : Matrix α κ ℝ) (hy : (Y*Yᵀ).PosDef)
    (hδ : 0 < δ) :
    (F * Z * test Y δ * Zᵀ).trace ≤ δ * noise F (Z * lift Y) := by
  have ht := trace_pos_prod hf (compress_psd (test_cap hy hδ) Z)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,sub_nonneg] at ht
  unfold noise
  rw [Matrix.mul_assoc (Z * lift Y)ᵀ F,trace_mul_comm (Z * lift Y)ᵀ _,transpose_mul]
  simp only [Matrix.mul_assoc] at ht ⊢
  exact ht

end TR03.Hard

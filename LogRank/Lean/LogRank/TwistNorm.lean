module

public import LogRank.SignBlocks

/-! Taking all equal-answer restrictions simultaneously costs at
most the trace norm of the concatenated sign conjugates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


variable {q : Y → ℝ} {A B : Matrix X X ℝ}

theorem twist_pairing (A B : Matrix X X ℝ) (f : X → Y → Bool)
    (hq : ∑ y, q y ^ 2 = 1) :
    (twist f q A * (twist f q B)ᵀ).trace = (A * Bᵀ).trace := by
  rw [trace,trace]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,diag_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← one_mul (A i x * _),← hq,Finset.sum_mul]
  apply sum_congr rfl
  intro y _
  simp only [twist,of_apply,transpose_apply]
  calc
    _ = (q y)^2 * (A i x * B i x) * (Paths.signed f i y)^2 * (Paths.signed f x y)^2 := by ring
    _ = _ := by rw [sign_square,sign_square,mul_one,mul_one]

theorem nuclear_twist (A : Matrix X X ℝ) (f : X → Y → Bool) (hq : ∑ y, q y ^ 2 = 1) :
    nuclear A ≤ nuclear (twist f q A) := by
  obtain ⟨U,hU,he⟩ := polar_test_exists A
  rw [← he,← twist_pairing A U f hq]
  exact PolarTest.bound (hU.twist f hq) _

theorem nuclear_keep (A : Matrix X X ℝ) (f : X → Y → Bool) (hq : ∑ y, q y ^ 2 = 1) :
    nuclear (keep f q A) ≤ nuclear (twist f q A) := by
  rw [keep_formula]
  apply (nuclear_smul _ (by norm_num : (0:ℝ) ≤ 1/2)).trans
  have h := nuclear_add (plainBlocks q A) (twist f q A)
  rw [nuclear_gram (plainBlocks_gram A hq)] at h
  linarith only [h,nuclear_twist A f hq]

theorem twist_cov (A : Matrix X X ℝ) (f : X → Y → Bool) (q : Y → ℝ) (i j : X) :
    (twist f q A * (twist f q A)ᵀ) i j =
    (A*Aᵀ) i j * ∑ y, q y^2 * Paths.signed f i y * Paths.signed f j y := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [twist,of_apply,transpose_apply]
  calc
    _ = A i x * A j x * (q y ^ 2 * Paths.signed f i y * Paths.signed f j y) *
        (Paths.signed f x y)^2 := by ring
    _ = _ := by rw [sign_square,mul_one]

end LogRank.Angle

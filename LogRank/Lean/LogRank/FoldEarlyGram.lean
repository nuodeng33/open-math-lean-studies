module

public import LogRank.BrookRatesProbe
public import LogRank.FoldKernel

/-! A diagonal lift with simultaneous operator and squared Frobenius bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

theorem lift_gram {A : Matrix I I ℝ} {x f : I → ℝ} {a : ℝ}
    (hA : A * Aᵀ = diagonal x) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1)
    (h : ∀ i, f i ≤ a^2 * x i) :
    ∃ C : Matrix I I ℝ, A * C = diagonal f ∧ Cost C (a^2) ∧
      Angle.mass C ≤ (a^2)^2 * Angle.mass A := by
  let y : I → ℝ := fun i => f i / x i
  have hy (i : I) : 0 ≤ y i := div_nonneg (hf i) (hx i)
  have hb (i : I) : y i ≤ a^2 := by
    rcases (hx i).eq_or_lt with hi|hi
    · rw [show y i = f i / x i from rfl,← hi,div_zero]
      exact sq_nonneg _
    exact (div_le_iff₀ hi).mpr (h i)
  have he (i : I) : x i * y i = f i := by
    rcases (hx i).eq_or_lt with hi|hi
    · have hh := h i
      rw [← hi,mul_zero] at hh
      rw [← hi,zero_mul]
      exact (hf i).antisymm hh
    exact mul_div_cancel₀ _ hi.ne'
  refine ⟨Aᵀ * diagonal y,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,hA,diagonal_mul_diagonal,funext he]
  · have hc : Cost (diagonal y * A) (a^2) := by
      apply RateGram.left hA
      intro i
      rw [sq,mul_assoc,mul_comm (y i) (x i),he]
      exact (mul_le_of_le_one_right (hy i) (hu i)).trans (hb i)
    simpa only [transpose_mul,diagonal_transpose] using hc.transp (sq_nonneg a)
  have hc := rate_diagonal (fun i => (abs_of_nonneg (hy i)).trans_le (hb i))
  exact (hc.right_mul (sq_nonneg _) Aᵀ).trans_eq (by rw [Angle.mass_trans])

end LogRank.Fold

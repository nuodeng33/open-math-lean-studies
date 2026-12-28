module

public import LogRank.ShrinkBounds

/-! Covariance preconditioning for a collection of samples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


theorem mass_rows (M : Matrix I J ℝ) : mass M = ∑ i, en (M i) := by
  simp only [mass_sum,en_sum]

theorem mass_cols (M : Matrix I J ℝ) : mass M = ∑ j, en (M.col j) :=
  (mass_trans M).symm.trans (mass_rows Mᵀ)

theorem mass_after (P : Matrix Z I ℝ) (M : Matrix I J ℝ) :
    mass (P*M) = ∑ j, en (P *ᵥ M.col j) := mass_cols _

theorem mass_residual (P : Matrix I I ℝ) (M : Matrix I J ℝ) :
    mass (M-P*M) = ∑ j, en (M.col j - P *ᵥ M.col j) := mass_cols _

theorem Shrink.compare (h : Shrink M t P) (B : Matrix I I ℝ) :
    mass (M-P*M) ≤ mass (M-B*M) + t * mass B := by
  classical
  let e : I → I → ℝ := fun i : I => Pi.single i (1:ℝ)
  have he (X : Matrix I I ℝ) (i : I) :
      Mᵀ *ᵥ (e i - X i) = (M-X*M) i := by
    rw [mulVec_sub,mulVec_transpose,mulVec_transpose]
    funext j
    simp [e,vecMul,Matrix.mul_apply,dotProduct]
  have hv (i : I) : P *ᵥ e i = P i := by
    rw [show e i = Pi.single i 1 from rfl,mulVec_single_one]
    exact congrArg (fun U : Matrix I I ℝ => U i) h.symmetric
  rw [mass_rows,mass_rows,mass_rows,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh := h.minimal (e i) (B i)
  rw [hv,he,he] at hh
  exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (en_nn _))).trans hh

theorem Shrink.left_mass (h : Shrink M t P) (B : Matrix Z I ℝ) :
    t * mass (B * P) ≤ mass (B*M) := by
  rw [mass_rows,mass_rows,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hv := h.output (B i)
  conv_rhs at hv => rw [mulVec_transpose]
  have hh : P *ᵥ B i = (B*P) i := by
    conv_lhs => rw [← h.symmetric,mulVec_transpose]
    rfl
  rw [hh] at hv
  exact hv

end LogRank.Compression

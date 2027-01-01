module

public import LogRank.HalveFlowSpectral

/-! Bounds for a rectangular array with orthogonal columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

open StatePick
variable {I H L : Type} [Fintype I] [Fintype H] [Fintype L] {A : Matrix H L ℝ}

theorem col_mass (B : Matrix H I ℝ) :
    mass B = ∑ i, B.col i ⬝ᵥ B.col i := by
  rw [mass_sum, sum_comm]
  simp only [dotProduct, col_apply, sq]

theorem test_mass (J : Matrix L H ℝ) (B : Matrix H I ℝ) :
    mass (J * B) = ∑ i, test J (B.col i) := by
  rw [col_mass]
  exact sum_congr rfl fun i _ => rfl

theorem col_op {B : Matrix H I ℝ} {a : ℝ}
    (ho : ∀ i j, i ≠ j → B.col i ⬝ᵥ B.col j = 0)
    (hb : ∀ i, B.col i ⬝ᵥ B.col i ≤ a^2) : opLE B a := by
  have hh : Bᵀ * B = diagonal (fun i => B.col i ⬝ᵥ B.col i) := by
    ext i j
    rw [diagonal_apply]
    change B.col i ⬝ᵥ B.col j = _
    split
    · rename_i h
      rw [h]
    exact ho _ _ ‹_›
  intro v
  rw [test_cov, hh, dotProduct, dotProduct, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal]
  linarith only [mul_le_mul_of_nonneg_left (hb i) (sq_nonneg (v i))]

theorem subset_sum (e : I ↪ L) (f : L → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hf j)

theorem image_dot (W : View (Aᵀ * A)) (i j : L) :
    (A *ᵥ W.O.col i) ⬝ᵥ (A *ᵥ W.O.col j) =
      W.d j * (if i = j then 1 else 0) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec,
    spectral_col W, dotProduct_smul, smul_eq_mul, spectral_dot]
  by_cases h : i = j
  · simp [h]
  simp [h, Ne.symm h]

theorem sq_smul (a : ℝ) (v : H → ℝ) :
    (a • v) ⬝ᵥ (a • v) = a^2 * (v ⬝ᵥ v) := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

end LogRank.HalveFlow

module

public import LogRank.SwapDualExtend

/-! Extract the ordered matrix and its exact Euclidean operator estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J]

def coeff (F : Matrix I J ℝ →ₗ[ℝ] ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => F (Matrix.single i j 1)

theorem coeff_pair (F : Matrix I J ℝ →ₗ[ℝ] ℝ) (M : Matrix I J ℝ) :
    F M = (M * (coeff F)ᵀ).trace := by
  have he (i j) : F (Matrix.single i j (M i j)) = M i j * coeff F i j := by
    change _ = M i j • F (Matrix.single i j 1)
    rw [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  calc
    _ = F (∑ i, ∑ j, Matrix.single i j (M i j)) := congrArg F (Matrix.matrix_eq_sum_single M)
    _ = _ := by simp only [map_sum,he,trace,diag_apply,Matrix.mul_apply,transpose_apply]

theorem coeff_read (F : Matrix I J ℝ →ₗ[ℝ] ℝ) (u : I → ℝ) (v : J → ℝ) :
    F (vecMulVec u v) = ((coeff F)ᵀ *ᵥ u) ⬝ᵥ v := by
  rw [coeff_pair,mulVec_transpose,← dotProduct_mulVec]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,vecMulVec_apply,mulVec,
    dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem nuc_pair (u : I → ℝ) (v : J → ℝ) :
    nuclear (vecMulVec u v)^2 ≤ (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  let L : Matrix I Unit ℝ := Matrix.of fun i _ => u i
  let P : Matrix Unit J ℝ := Matrix.of fun _ j => v j
  have e : vecMulVec u v = L * P := by
    ext i j
    simp [Matrix.mul_apply,L,P,vecMulVec_apply]
  have hl : mass L = u ⬝ᵥ u := by simp [mass_sum,dotProduct,L,sq]
  have hp : mass P = v ⬝ᵥ v := by simp [mass_sum,dotProduct,P,sq]
  rw [e,← hl,← hp]
  exact nuclear_charge _ _

theorem coeff_bound (F : Matrix I J ℝ →ₗ[ℝ] ℝ)
    (hf : ∀ M, F M ≤ s * nuclear M) (u : I → ℝ) :
    ((coeff F)ᵀ *ᵥ u) ⬝ᵥ ((coeff F)ᵀ *ᵥ u) ≤ s^2 * (u ⬝ᵥ u) := by
  let v := (coeff F)ᵀ *ᵥ u
  have ha : v ⬝ᵥ v ≤ s * nuclear (vecMulVec u v) := by
    simpa only [coeff_read] using hf (vecMulVec u v)
  have hb := (pow_le_pow_left₀ (Angle.nn v) ha 2).trans
    ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left (nuc_pair u v) (sq_nonneg s)))
  rcases (Angle.nn v).eq_or_lt with h|h
  · change v ⬝ᵥ v ≤ _
    exact h.symm.trans_le (mul_nonneg (sq_nonneg _) (Angle.nn _))
  rw [sq (v ⬝ᵥ v),← mul_assoc] at hb
  exact le_of_mul_le_mul_right hb h

end LogRank.SwapDual

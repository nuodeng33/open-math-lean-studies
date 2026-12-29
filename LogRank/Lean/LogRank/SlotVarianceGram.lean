module

public import LogRank.PairLawAverage
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The Gram matrix of centered rank-one projections from mutually unbiased bases. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotVariance

open Finset Matrix Angle
open scoped Classical Kronecker

variable {T D I J Z : Type} [Fintype D]

/-- The projection onto a basis vector, centered at the scalar matrix of trace one. -/
def centered (a : T → D → D → ℝ) (z : T × D) : Matrix D D ℝ :=
  vecMulVec (a z.1 z.2) (a z.1 z.2) - (Fintype.card D : ℝ)⁻¹ • 1

theorem centered_inner [Nonempty D] (a : T → D → D → ℝ)
    (ha : ∀ p i j, a p i ⬝ᵥ a p j = if i = j then 1 else 0) (z w : T × D) :
    (centered a z * (centered a w)ᵀ).trace =
      (a z.1 z.2 ⬝ᵥ a w.1 w.2)^2 - (Fintype.card D : ℝ)⁻¹ := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have hn : ∀ p i, a p i ⬝ᵥ a p i = 1 := fun p i => by simp [ha]
  simp only [centered,transpose_sub,transpose_vecMulVec,transpose_smul,transpose_one,
    Matrix.sub_mul,Matrix.mul_sub,vecMulVec_mul_vecMulVec,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,trace_sub,trace_smul,
    trace_vecMulVec,trace_one,dotProduct_smul,smul_eq_mul,hn,inv_mul_cancel₀ hd]
  ring

theorem centered_gram [Nonempty D] (a : T → D → D → ℝ)
    (ha : ∀ p i j, a p i ⬝ᵥ a p j = if i = j then 1 else 0)
    (hu : ∀ p q, p ≠ q → ∀ i j, (a p i ⬝ᵥ a q j)^2 = 1 / (Fintype.card D : ℝ))
    (p q : T) (i j : D) :
    (centered a (p,i) * (centered a (q,j))ᵀ).trace =
      if p = q then (if i = j then 1 else 0) - (Fintype.card D : ℝ)⁻¹ else 0 := by
  rw [centered_inner a ha]
  by_cases hp : p = q
  · subst q
    by_cases hi : i = j <;> simp [ha,hi]
  simp [hu p q hp,hp]

theorem kron_inner [Fintype I] (A B : Matrix D D ℝ) (V W : Matrix I I ℝ) :
    ((A ⊗ₖ V) * (B ⊗ₖ W)ᵀ).trace = (A * Bᵀ).trace * (V * Wᵀ).trace := by
  rw [show (B ⊗ₖ W)ᵀ = Bᵀ ⊗ₖ Wᵀ from rfl,← mul_kronecker_mul,trace_kronecker]

theorem mass_total [Fintype I] [Fintype J] [Fintype Z] (A : Z → Matrix I J ℝ) :
    mass (∑ z, A z) = ∑ z, ∑ w, (A z * (A w)ᵀ).trace := by
  rw [mass,transpose_sum,Matrix.sum_mul,Matrix.trace_sum]
  simp only [Matrix.mul_sum,Matrix.trace_sum]

end LogRank.SlotVariance

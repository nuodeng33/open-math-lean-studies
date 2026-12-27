module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Star.Real

/-!
Ridge regularization gives bounded test functions even when the
proposed spanning columns have unbounded coefficients or lose rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Ridge

open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def gram {R : Type} [CommRing R] (B : Matrix I J R) : Matrix I I R :=
  1 + B * Bᵀ

theorem gram_pos (B : Matrix I J ℝ) : 0 < (gram B).det := by
  have h : (B * Bᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose B
  exact (PosDef.one.add_posSemidef h).det_pos

def residual (B : Matrix I J ℝ) (u : I → ℝ) : I → ℝ :=
  (gram B).det⁻¹ • (gram B).cramer u

def loss (B : Matrix I J ℝ) (u : I → ℝ) : ℝ :=
  residual B u ⬝ᵥ u

theorem residual_eq (B : Matrix I J ℝ) (u : I → ℝ) :
    residual B u + B *ᵥ Bᵀ *ᵥ residual B u = u := by
  have h : gram B *ᵥ residual B u = u := by
    rw [residual,mulVec_smul,mulVec_cramer,inv_smul_smul₀ (gram_pos B).ne']
  rwa [gram,add_mulVec,one_mulVec,← mulVec_mulVec] at h

theorem loss_eq (B : Matrix I J ℝ) (u : I → ℝ) :
    loss B u = residual B u ⬝ᵥ residual B u +
      (Bᵀ *ᵥ residual B u) ⬝ᵥ (Bᵀ *ᵥ residual B u) := by
  unfold loss
  conv => lhs; rhs; rw [← residual_eq B u]
  rw [dotProduct_add,dotProduct_mulVec,← mulVec_transpose]

omit [DecidableEq I] in
theorem self_nonneg (v : I → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem residual_le (B : Matrix I J ℝ) (u : I → ℝ) :
    residual B u ⬝ᵥ residual B u ≤ loss B u := by
  rw [loss_eq]
  exact le_add_of_nonneg_right (self_nonneg _)

theorem loss_nonneg (B : Matrix I J ℝ) (u : I → ℝ) : 0 ≤ loss B u :=
  (self_nonneg _).trans (residual_le B u)

theorem loss_le (B : Matrix I J ℝ) (u : I → ℝ) : loss B u ≤ u ⬝ᵥ u := by
  have h := self_nonneg (u - residual B u)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u (residual B u)] at h
  have hh := residual_le B u
  unfold loss at *
  linarith

theorem loss_le_coeff (B : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) (he : B *ᵥ v = u) :
    loss B u ≤ v ⬝ᵥ v := by
  have h := self_nonneg (v - Bᵀ *ᵥ residual B u)
  have hx : (Bᵀ *ᵥ residual B u) ⬝ᵥ v = loss B u := by
    rw [mulVec_transpose,← dotProduct_mulVec,he,loss]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm v (Bᵀ *ᵥ residual B u),hx] at h
  linarith [loss_eq B u, self_nonneg (residual B u)]

omit [DecidableEq I] in
private theorem gap (v w : I → ℝ) :
    0 ≤ v ⬝ᵥ v - w ⬝ᵥ v - (w ⬝ᵥ v - w ⬝ᵥ w) := by
  have h := self_nonneg (v-w)
  rwa [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm v w] at h

/-- A feasible coefficient choice certifies a loss bound without
requiring the columns of the dictionary to be independent. -/
theorem least_squares (B : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) :
    loss B u ≤ (u - B *ᵥ v) ⬝ᵥ (u - B *ᵥ v) + v ⬝ᵥ v := by
  let a := residual B u
  let b := Bᵀ *ᵥ a
  let w := u - B *ᵥ v
  have h₁ := gap w a
  have h₂ := gap v b
  have h₃ : a ⬝ᵥ w + b ⬝ᵥ v = loss B u := by
    unfold w b
    rw [dotProduct_sub,dotProduct_mulVec,mulVec_transpose,sub_add_cancel]
    rfl
  have h₄ : loss B u = a ⬝ᵥ a + b ⬝ᵥ b := loss_eq _ _
  change loss B u ≤ w ⬝ᵥ w + v ⬝ᵥ v
  linarith

theorem recover (B : Matrix I J ℝ) (u : I → ℝ) :
    ∃ v : J → ℝ, ∀ i, (u i - (B *ᵥ v) i)^2 ≤ loss B u := by
  refine ⟨Bᵀ *ᵥ residual B u,fun i => ?_⟩
  have h := congrFun (residual_eq B u) i
  rw [Pi.add_apply] at h
  rw [show u i - (B *ᵥ Bᵀ *ᵥ residual B u) i = residual B u i by linarith]
  rw [sq]
  apply le_trans _ (residual_le B u)
  exact single_le_sum (f := fun j => residual B u j * residual B u j)
    (fun _ _ => mul_self_nonneg _) (mem_univ _)

end LogRank.Ridge

import SignAcross481
import SignDifferential481

/-! The sign of a change of coordinates at a single regular point. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

open SignComparison

private theorem point_sign_eval {M N : (ModuleCat.{0} ℤ)ᵒᵖ}
    (u v : M ⟶ N) (w : N ⟶ intOp) (p : Prop) [Decidable p]
    (e : u ≫ (if p then 𝟙 N else -𝟙 N) = v) :
    (v ≫ w).unop (1 : ℤ) =
      if p then (u ≫ w).unop (1 : ℤ) else -(u ≫ w).unop (1 : ℤ) := by
  rw [← e]
  split
  · rw [Category.comp_id]
  · rw [Preadditive.comp_neg, Category.comp_id, Preadditive.neg_comp]
    rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem signedPoint_change (φ ψ : OpenPartialHomeomorph X SignModel) (x : X)
    (hx : x ∈ φ.source) (hy : x ∈ ψ.source) (A : SignModel ≃L[ℝ] SignModel)
    (ha : HasFDerivAt (ψ ∘ φ.symm) A.toContinuousLinearMap (φ x)) :
    signedPoint ψ x hy =
      if 0 < LinearMap.det A.toLinearEquiv.toLinearMap then signedPoint φ x hx
      else -signedPoint φ x hx := by
  have he := centered_derivative φ ψ x hx hy A ha
  rw [derivative_sign] at he
  exact point_sign_eval _ _ signOrigin.hom _ he

#print axioms signedPoint_change
end
end MultiplicationBudget.DropUnion.Twisted481

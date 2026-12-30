module

public import LogRank.Mail
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean columns and the cost of making independent functions vanish. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Mail
open LogRankConjecture

def col {X Y : Type} [Fintype X] (f : X → Y → Bool) (y : Y) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 (fun i => commMatrix f i y)

variable {X Y : Type} [Fintype X]

@[simp] theorem col_apply (f : X → Y → Bool) (y : Y) (i : X) :
    col f y i = commMatrix f i y := rfl

theorem col_injective (f : X → Y → Bool) (y z : Y) :
    col f y = col f z ↔ (fun i => f i y) = (fun i => f i z) := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun v : EuclideanSpace ℝ X => v i) h
    cases hy : f i y <;> cases hz : f i z <;> simp [commMatrix,hy,hz] at hi ⊢
  intro h
  ext i
  rw [col_apply,col_apply,commMatrix,commMatrix,congrFun h i]

def Sturdy (V : Submodule ℝ (EuclideanSpace ℝ X)) (τ : ℝ) : Prop :=
  ∀ (S : Finset X), S.Nonempty → ∀ (t : ℕ) (b : Fin t → EuclideanSpace ℝ X),
    LinearIndependent ℝ b → (∀ j, b j ∈ V) → (∀ i ∈ S, ∀ j, b j i = 0) →
      τ * t ≤ Real.log (Fintype.card X : ℝ) - Real.log (S.card : ℝ)

end LogRank.Mail

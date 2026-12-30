import KSFullCarrierGraph

namespace KSCarrier
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

variable [Preadditive C] {U : Objects C} (x : Arrows U)

def paired :=
  (∀ p, opening x p false = opening x p true) ∧
  (∀ i j, crossing x i j false = crossing x i j true) ∧
  (∀ p, closing x p false = closing x p true)

def productsLive :=
  (∀ p i, opening x p i ≠ 0) ∧
  (∀ i j p, crossing x i j p ≠ 0) ∧
  (∀ p j, closing x p j ≠ 0)

def allArrows :=
  (∀ i, x.α i ≠ 0) ∧ (∀ p i, x.β p i ≠ 0) ∧
  (∀ p j, x.γ p j ≠ 0) ∧ (∀ j, x.δ j ≠ 0)

def signed (flip : Bool) :=
  (∀ p, ShiftedHom.comp (x.α false)
        (if flip && p then -x.β p false else x.β p false) (show (1:ℤ)+1=2 by decide) +
      ShiftedHom.comp (-x.α true)
        (if flip && p then -x.β p true else x.β p true) (show (1:ℤ)+1=2 by decide) = 0) ∧
  (∀ i j, ShiftedHom.comp (x.β false i) (x.γ false j) (show (1:ℤ)+1=2 by decide) +
      ShiftedHom.comp (if flip then -x.β true i else x.β true i)
        (if flip then x.γ true j else -x.γ true j) (show (1:ℤ)+1=2 by decide) = 0) ∧
  ∀ p, ShiftedHom.comp (if (!flip) && p then -x.γ p false else x.γ p false)
        (x.δ false) (show (1:ℤ)+1=2 by decide) +
      ShiftedHom.comp (if (!flip) && p then -x.γ p true else x.γ p true)
        (-x.δ true) (show (1:ℤ)+1=2 by decide) = 0

def verified := paired x ∧ productsLive x ∧ allArrows x ∧ ∀ flip, signed x flip

end
end KSCarrier
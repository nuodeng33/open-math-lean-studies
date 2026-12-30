import KSFullArrowOnce

namespace KSArrow
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSUnary (Arrow Coef pair realizes ProductRule)

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C]
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
variable {U : KSDeck.System A} {W : KSDeck.System B} {Z : KSDeck.System C}
    {b : Bool} {F : V → A} {G : V → B} (M : KSPlane.Lift Z)
    (P : ProductRule U.data W.data Z.data)

def success (x : Realization U b F) (y : Realization W (!b) G) :=
  (pair U.data b).nonzero x.val.a ∧ (pair W.data (!b)).nonzero y.val.a ∧
  M.actual (fun z => P.value (F z) (G z)) (P.multiply b x.val y.val)

theorem successful (x : Realization U b F) (y : Realization W (!b) G)
    (h : P.value (F 0) (G 0) ≠ 0) : success M P x y :=
  ⟨present x (separate _ h).1,present y (separate _ h).2,
    ProductRule.actual M P x.property y.property⟩

def independent (U : KSDeck.System A) (b : Bool) (F : V → A)
    (W : KSDeck.System B) (G : V → B) (Z : KSDeck.System C)
    (M : KSPlane.Lift Z) (P : ProductRule U.data W.data Z.data) :=
  Nonempty (Realization U b F) ∧ Nonempty (Realization W (!b) G) ∧
    ∀ (x : Realization U b F) (y : Realization W (!b) G), success M P x y

end
end KSArrow
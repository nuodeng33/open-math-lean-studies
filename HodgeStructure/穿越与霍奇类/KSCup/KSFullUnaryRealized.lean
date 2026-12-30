import KSFullUnaryBilinear

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ Sec Data V R)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C]
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]

namespace ProductRule
variable {U : Data A} {W : Data B} {Z : Data C} (B₀ : ProductRule U W Z)

/-- Multiply two single-support cochains. If the first factor removes the
second normal pair we identify the resulting tensor with the fixed order. -/
def multiply (b : Bool) (x : Arrow (pair U b)) (y : Arrow (pair W (!b))) :
    (KSPlane.grid C).Total := by
  cases b
  · exact ((B₀.packed false true).full x y).row
  exact ((B₀.packed true false).full x y).swap.row

theorem closed (b : Bool) (x : Arrow (pair U b)) (y : Arrow (pair W (!b))) :
    (KSPlane.nerve Z).cech.Cycle (B₀.multiply b x y) ∧
    ∀ m w, B₀.multiply b x y 0 (m,w) 3 3 = B₀.combine x.a y.a m := by
  cases b
  · exact pairCycle (B₀.packed false true) _ _
  exact reversedCycle (B₀.packed true false) _ _

theorem constant {b : Bool} {x : Arrow (pair U b)} {y : Arrow (pair W (!b))}
    {f : V → A} {g : V → B} (r : realizes U b f x) (s : realizes W (!b) g y) :
    KSPlane.displays Z (fun z => B₀.value (f z) (g z)) (B₀.multiply b x y) := by
  obtain ⟨h,t⟩ := B₀.closed b x y
  refine ⟨h,fun m z u => ?_⟩
  have a (i : Bool) : KSReframe.normal i z := by
    cases i
    · exact u.2.2
    exact ⟨u.1,u.2.1⟩
  have e := t m KSPlane.base
  erw [e]
  change B₀.value ((x.a m).val z) ((y.a m).val z) = _
  rw [r _ _ (a b),s _ _ (a (!b))]

theorem actual {T : KSDeck.System C} (M : KSPlane.Lift T)
    (P : ProductRule U W T.data) {b : Bool}
    {x : Arrow (pair U b)} {y : Arrow (pair W (!b))}
    {f : V → A} {g : V → B} (r : realizes U b f x) (s : realizes W (!b) g y) :
    M.actual (fun z => P.value (f z) (g z)) (P.multiply b x y) :=
  (M.actualIff _ _).mpr (P.constant r s)

end ProductRule

variable (U : KSDeck.System A) (W : KSDeck.System B) (Z : KSDeck.System C)

def applyRule : ProductRule U.data (U.hom W).data W.data where
  value := LinearMap.applyₗ
  equivariance := by
    intro a z x F
    change (W.U a z).symm (F x) =
      ((LinearEquiv.arrowCongr (U.U a z) (W.U a z)).symm F) ((U.U a z).symm x)
    change _ = (W.U a z).symm (F (U.U a z ((U.U a z).symm x)))
    rw [LinearEquiv.apply_symm_apply]

def composeRule : ProductRule (U.hom W).data (W.hom Z).data (U.hom Z).data where
  value := (LinearMap.llcomp ℂ A B C).flip
  equivariance := by
    intro a z X Y
    apply LinearMap.ext
    intro x
    change (Z.U a z).symm (Y (X (U.U a z x))) =
      (Z.U a z).symm (Y (W.U a z ((W.U a z).symm (X (U.U a z x)))))
    rw [LinearEquiv.apply_symm_apply]

end
end KSUnary
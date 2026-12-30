import KSFullUnaryActual

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ Sec Data V R)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C]
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]

structure ProductRule (U : Data A) (W : Data B) (Z : Data C) where
  value : A →ₗ[ℂ] B →ₗ[ℂ] C
  equivariance : ∀ a z x y,
    Z.frame a z (value x y) = value (U.frame a z x) (W.frame a z y)

namespace ProductRule
variable {U : Data A} {W : Data B} {Z : Data C} (B₀ : ProductRule U W Z)

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] in
theorem regular {X : V → A} {Y : V → B} (x : KSDeck.reg X) (y : KSDeck.reg Y) :
    KSDeck.reg (fun z => B₀.value (X z) (Y z)) := by
  apply KSDeck.variableApply (fun z => B₀.value (X z)) _ y
  intro u
  exact KSDeck.post x (B₀.value.flip u)

def output (x : Coef A) (y : Coef B) : Coef C :=
  fun m => ⟨fun z => B₀.value ((x m).val z) ((y m).val z),
    B₀.regular (KSDeck.analytic _) (KSDeck.analytic _)⟩

def combine : Coef A →+ Coef B →+ Coef C where
  toFun x := {
    toFun := B₀.output x
    map_zero' := funext fun _ => Subtype.ext (funext fun _ => map_zero _)
    map_add' _ _ := funext fun _ => Subtype.ext (funext fun _ => map_add _ _ _) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    funext m
    apply Subtype.ext
    funext z
    change B₀.value 0 ((y m).val z) = 0
    rw [map_zero]
    rfl
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro t
    funext m
    apply Subtype.ext
    funext z
    change B₀.value ((x m).val z+(y m).val z) ((t m).val z) =
      B₀.value ((x m).val z) _ + B₀.value ((y m).val z) _
    rw [map_add]
    rfl

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] in
theorem scaleLeft (r : R) (x : Coef A) (y : Coef B) :
    B₀.combine (r • x) y = r • B₀.combine x y := by
  funext m
  apply Subtype.ext
  funext z
  exact DFunLike.congr_fun (map_smul B₀.value (r.val z) ((x m).val z)) ((y m).val z)

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] in
theorem scaleRight (r : R) (x : Coef A) (y : Coef B) :
    B₀.combine x (r • y) = r • B₀.combine x y := by
  funext m
  apply Subtype.ext
  funext z
  exact map_smul (B₀.value ((x m).val z)) (r.val z) ((y m).val z)

def packed (b c : Bool) :
    Coupling (pair U b) (pair W c) (transport Z) (equations b) (equations c) where
  W := B₀.combine
  motion := by
    intro a x y
    funext m
    apply Subtype.ext
    funext z
    exact B₀.equivariance a.2 z ((x (m+a.1)).val (KSDeck.shift a.2 z))
      ((y (m+a.1)).val (KSDeck.shift a.2 z))
  first := B₀.scaleLeft _
  second := B₀.scaleLeft _
  third := B₀.scaleRight _
  fourth := B₀.scaleRight _

end ProductRule

end
end KSUnary
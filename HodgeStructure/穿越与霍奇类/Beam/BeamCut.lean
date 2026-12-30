import BeamLoss
namespace Sections
open Module Submodule
noncomputable section
variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    {X Y : Type*} [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X]
    [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y]
    [FiniteDimensional k X]

theorem cut {Z : Type*} [AddCommGroup Z] [Module A Z] [Module k Z] [IsScalarTower k A Z]
    (m : Ideal A) (f : X →ₗ[A] Y) (g : X →ₗ[A] Z) (P : Submodule A X)
    (hz : ∀ x, f x=0 → g x=0 → x=0) :
    need k m P ≤ need k m (P.map f) +
      need k m ((P ⊓ LinearMap.ker f : Submodule A X).map g) := by
  rw [leave k m g (P ⊓ LinearMap.ker f : Submodule A X) (fun x hx => hz x hx.2)]
  exact lose k m f P

end
end Sections

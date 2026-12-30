import KSFullMaterialSizes

namespace KSMaterial
open CategoryTheory KSActiveChart
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface PairFibre FourFibre)
open KSSpine (PB PM)
open KSNetwork (Nodes regular)
open KSCocycleRows (rows)
open KSAnchorChart (degree)

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
    {s t : Fin 6} {G : Nodes X Y Z} (τ : KSTurning.Twist) (h : regular s t G)

theorem five (p : V) (a : Module.finrank ℂ X=4) (b : Module.finrank ℂ Y=16)
    (c : Module.finrank ℂ Z=4) :
    (planeMap s (τ.axis.f p) ∈ surface s → atRow s p (rows τ h).root 2) ∧
    (∀ i, KSReframe.simple s i (planeMap s (τ.axis.f p)) → atRow s p ((rows τ h).west i) 1) ∧
    (∀ r, atRow s p ((rows τ h).center r) 0) ∧
    (∀ i, KSReframe.simple t i (planeMap s (τ.axis.f p)) → atRow s p ((rows τ h).east i) 1) ∧
    (planeMap s (τ.axis.f p) ∈ surface t → atRow s p (rows τ h).finish 2) := by
  exact ⟨start τ h p,west τ h p a,center τ h p b,east τ h p c,finish τ h p⟩

end
end KSMaterial
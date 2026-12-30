import KSFullTurnLift

namespace KSTurn
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V Data Sec)
open KSPlane (grid nerve)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A] {U : Data A}
variable {F H : V → A} {x y : (grid A).Total}

theorem equalClasses (f : KSPlane.displays U F x) (g : KSPlane.displays U H y)
    (e : KSDeck.Data.along F H) (n : F 0 ≠ 0) :
    (nerve U).cech.EqualNonzero x y := by
  have p := U.allCycles F H e n _ _ (KSPlane.displaysDown U f) (KSPlane.displaysDown U g)
  exact ⟨(KSPlane.downSame _ f.1 g.1).mp p.1,
    fun u => p.2.1 ((KSPlane.downZero _ f.1).mpr u),
    fun u => p.2.2 ((KSPlane.downZero _ g.1).mpr u)⟩

end
end KSTurn
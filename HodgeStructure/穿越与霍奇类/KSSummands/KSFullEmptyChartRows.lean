import KSFullEmptyChartAway

namespace KSEmptyChart
open CategoryTheory KSLocalMove KSVanish
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap surface)
open KSNetwork (Nodes regular)
open KSCocycleRows (rows)
open KSDetection (root endStage)
open KSConductor (mapped)
open KSVanish (moved)
open scoped KSSite KSProbe

def absent (s : Fin 6) (p : V) (X : KSCocycleRows.Row) := KSVanish.void ((mapped s p).obj X)

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    {s t : Fin 6} {G : Nodes X Y Z} (τ : KSTurning.Twist) (h : regular s t G)

theorem outside (p : V) :
    (planeMap s (τ.axis.f p) ∉ surface s → absent s p (rows τ h).root) ∧
    (∀ i, ¬KSReframe.simple s i (planeMap s (τ.axis.f p)) → absent s p ((rows τ h).west i)) ∧
    (∀ i, ¬KSReframe.simple t i (planeMap s (τ.axis.f p)) → absent s p ((rows τ h).east i)) ∧
    (planeMap s (τ.axis.f p) ∉ surface t → absent s p (rows τ h).finish) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun e => moved τ (KSRealign.finite _) s (root h) (start s e)
  · exact fun i e => moved τ (KSRealign.finite _) s (KSDetection.west h i) (west s i X e)
  · exact fun i e =>
      moved τ (KSRealign.product _ _) s (KSDetection.east h i) (east s t i Z e)
  exact fun e => moved τ (KSRealign.product _ _) s (endStage h) (finish s t e)

end
end KSEmptyChart
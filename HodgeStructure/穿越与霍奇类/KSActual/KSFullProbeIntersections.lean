import KSFullProbeProducts

namespace KSProbe
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap surface)
open KSReframe (simple)
open KSRidge (here)
open KSPorts (onSupport)
open KSLocal (Reflection)
variable (s t : Fin 6) (u : Bool → Bool → Fin 6)

def intersections :=
  ∀ i j z, simple s i z → simple t j z → z ∈ surface (u i j)

theorem forward : intersections 4 5 Reflection.which := by
  intro i j z a b
  cases i <;> cases j <;> exact ⟨a,b⟩

theorem backward : intersections 5 4 KSVisible.swap := by
  intro i j z a b
  cases i <;> cases j <;> exact ⟨b,a⟩

theorem samePoint (p : V) :
    here s t p ↔ planeMap s p ∈ surface t := by
  rw [here,onSupport,KSProjection.move]

end
end KSProbe
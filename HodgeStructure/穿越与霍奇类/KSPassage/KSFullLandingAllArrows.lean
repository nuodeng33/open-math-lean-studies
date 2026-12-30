import KSFullLandingNonzero

namespace KSLanding
open KSJet KSSheaf
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRidge (Diagram here)
open KSPorts (onSupport)
open KSNetwork (Nodes)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}
    (h : diagram s t L)

variable (z : V) [HasDerivedCategory.{1} (Cat z)]

variable (k : Bool → Bool → Fin 6) (w : KSVisible.allProducts s t L k)
include w

theorem initial (g : onSupport s z) :
    (∀ i, first h z i ≠ 0) ∧ ∀ p i, second h z p i ≠ 0 := by
  have q (p i : Bool) : first h z i ≠ 0 ∧ second h z p i ≠ 0 :=
    necessary source (enters i) middle (a h i) (h.1.1.1 i) (b h p i)
      (h.1.1.2.1 p i) z (openingNonzero h z k w g p i)
  exact ⟨fun i => (q false i).1,fun p i => (q p i).2⟩

theorem terminal (g : here s t z) :
    (∀ p j, third h z p j ≠ 0) ∧ ∀ j, fourth h z j ≠ 0 := by
  have q (p j : Bool) : third h z p j ≠ 0 ∧ fourth h z j ≠ 0 :=
    necessary middle (leaves s t j) (target s t) (c h p j) (h.1.1.2.2.1 p j)
      (d h j) (h.1.1.2.2.2 j) z (closingNonzero h z k w g p j)
  exact ⟨fun p j => (q p j).1,fun j => (q false j).2⟩

end
end KSLanding
import KSFullLandingAllArrows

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

def active (k : Bool → Bool → Fin 6) :=
  paired h z ∧
  (onSupport s z → (∀ i, first h z i ≠ 0) ∧ (∀ p i, second h z p i ≠ 0) ∧
    ∀ p i, opening h z p i ≠ 0) ∧
  (∀ i j, here s (k i j) z → ∀ p, crossing h z i j p ≠ 0) ∧
  (here s t z → (∀ p j, third h z p j ≠ 0) ∧ (∀ j, fourth h z j ≠ 0) ∧
    ∀ p j, closing h z p j ≠ 0)

theorem onSupportAll (k : Bool → Bool → Fin 6) (w : KSVisible.allProducts s t L k)
    (e : KSNetwork.products s t L N) : active h z k :=
  ⟨commutative h z e,fun g => ⟨(initial h z k w g).1,(initial h z k w g).2,
    openingNonzero h z k w g⟩,crossingNonzero h z k w,
    fun g => ⟨(terminal h z k w g).1,(terminal h z k w g).2,closingNonzero h z k w g⟩⟩

local instance canonicalZero : HasDerivedCategory.{1} (Cat 0) :=
  HasDerivedCategory.standard (Cat 0)

def atOrigin :=
  paired h 0 ∧ (∀ i, first h 0 i≠0) ∧ (∀ p i, second h 0 p i≠0) ∧
    (∀ p j, third h 0 p j≠0) ∧ (∀ j, fourth h 0 j≠0) ∧
    (∀ p i, opening h 0 p i≠0) ∧ (∀ i j p, crossing h 0 i j p≠0) ∧
    ∀ p j, closing h 0 p j≠0

theorem origin (k : Bool → Bool → Fin 6)
    (c : active h 0 k) : atOrigin h := by
  obtain ⟨u,v,w⟩ := c.2.1 (KSPorts.center s)
  obtain ⟨r,l,m⟩ := c.2.2.2 (KSRidge.origin s t)
  exact ⟨c.1,u,v,r,l,w,fun i j => c.2.2.1 i j (KSRidge.origin s _),m⟩

end
end KSLanding
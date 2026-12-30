import KSFullLandingSupports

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

def attained (k : Bool → Bool → Fin 6) :=
  (∀ z : V, letI := HasDerivedCategory.standard (Cat z); active h z k) ∧
  atOrigin h

theorem actual (k : Bool → Bool → Fin 6) (w : KSVisible.allProducts s t L k)
    (e : KSNetwork.products s t L N) : attained h k := by
  constructor
  · intro z
    let := HasDerivedCategory.standard (Cat z)
    exact onSupportAll h z k w e
  let := HasDerivedCategory.standard (Cat 0)
  exact origin h k (onSupportAll h 0 k w e)

open KSCovering (forward backward)

def realized (B : KSReceipt.Tables) :=
  KSDetection.statement B ∧
  attained (forward (B false)) KSLocal.Reflection.which ∧
  attained (backward (B true)) KSVisible.swap

theorem check (B : KSReceipt.Tables) : realized B :=
  ⟨KSDetection.checked B,
    actual _ _ (KSVisible.forward _) (KSNetwork.paths (B false)),
    actual _ _ (KSVisible.backward _) (KSNetwork.dualPaths (B true))⟩

theorem all : (∃ B : KSReceipt.Tables, realized B) ∧ (∀ B : KSReceipt.Tables, realized B) :=
  ⟨KSDetection.all.2.1.imp (fun B _ => check B),check⟩

end
end KSLanding
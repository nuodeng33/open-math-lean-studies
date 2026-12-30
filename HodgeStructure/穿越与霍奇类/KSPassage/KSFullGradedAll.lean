import KSFullGradedDetection

namespace KSGraded
open KSChannel KSClasses
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRidge (Diagram r left right last here)
open KSPorts (onSupport)
open KSDeck (V)
open KSBlock (defaultD)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z}

variable (h : Proper s t L)

def witness (u : Bool → Bool → Fin 6) :=
  relation h ∧ detected h u ∧ allEdges h

open KSSpine (positive negative)
variable {Λ : KSSeed.LatticeMap} (D : KSSingle.Twelve Λ)

theorem first : Proper 4 5 (positive D) :=
  ⟨KSSpine.direct D,KSChannel.forward D⟩

theorem second : Proper 5 4 (negative D) :=
  ⟨KSSpine.reverse D,KSChannel.backward D⟩

theorem forward : witness (first D) KSLocal.Reflection.which :=
  ⟨valid _ (KSFlow.forward D),seen _ _ (KSVisible.forward D),each _ (KSVisible.direct D)⟩

theorem backward : witness (second D) KSVisible.swap :=
  ⟨valid _ (KSFlow.backward D),seen _ _ (KSVisible.backward D),each _ (KSVisible.reverse D)⟩

def certified (B : KSReceipt.Tables) :=
  KSFlow.coherent 4 5 (positive (B false)) ∧
  KSFlow.coherent 5 4 (negative (B true)) ∧
  witness (first (B false)) KSLocal.Reflection.which ∧
  witness (second (B true)) KSVisible.swap ∧
  KSFive.certified B

theorem checked (B : KSReceipt.Tables) : certified B :=
  ⟨KSFlow.forward _,KSFlow.backward _,forward _,backward _,KSFive.checked _⟩

/-- On the cohomology of each fibre, the two unsigned paths coincide
in every integer degree. Each path and every arrow is detected by an
actual nonzero complex-linear map over the indicated support. -/
theorem all :
    (∃ B : KSReceipt.Tables, certified B) ∧
    (∀ B : KSReceipt.Tables, certified B) :=
  ⟨KSFive.all.1.imp (fun B _ => checked B),checked⟩

end
end KSGraded
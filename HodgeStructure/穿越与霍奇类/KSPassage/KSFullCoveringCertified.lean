import KSFullCoveringImages

namespace KSCovering
open KSSections KSSheaf
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z}

open KSRegular (Model simple each)
open KSRidge (here)
open KSPorts (onSupport)
open KSFibre (cannot)
variable (h : diagram s t L)

def accepted (k : Bool → Bool → Fin 6) :=
  (∀ i, acts source (enters i) (a h i)) ∧
  (∀ p i, acts (enters i) middle (b h p i)) ∧
  (∀ p j, acts middle (leaves s t j) (c h p j)) ∧
  (∀ j, acts (leaves s t j) (target s t) (d h j)) ∧
  relation h ∧ firstOrder s t L ∧ secondOrder s t L k

theorem checkedMaps (k : Bool → Bool → Fin 6) (u : simultaneous s t L)
    (v : KSVisible.singles s t L) (w : KSVisible.allProducts s t L k) :
    accepted h k := by
  obtain ⟨α,β,γ,δ⟩ := allEdges h
  exact ⟨α,β,γ,δ,valid h u,singles h k (pairs k w) v,pairs k w⟩

open KSSpine (positive negative)
variable {Λ : KSSeed.LatticeMap} (D : KSSingle.Twelve Λ)
theorem forward : diagram 4 5 (positive D) :=
  ⟨KSGraded.first D,KSLifts.direct D⟩

theorem backward : diagram 5 4 (negative D) :=
  ⟨KSGraded.second D,KSLifts.reverse D⟩

def verified (B : KSReceipt.Tables) :=
  KSGraded.certified B ∧ accepted (forward (B false)) KSLocal.Reflection.which ∧
    accepted (backward (B true)) KSVisible.swap

theorem allAt (B : KSReceipt.Tables) : verified B :=
  ⟨KSGraded.checked B,checkedMaps (forward (B false)) _ (KSSheaf.direct _)
    (KSVisible.direct _) (KSVisible.forward _),
    checkedMaps (backward (B true)) _ (KSSheaf.opposite _) (KSVisible.reverse _) (KSVisible.backward _)⟩

theorem all : (∃ B : KSReceipt.Tables, verified B) ∧ (∀ B : KSReceipt.Tables, verified B) :=
  ⟨KSGraded.all.1.imp (fun B _ => allAt B),allAt⟩

end
end KSCovering
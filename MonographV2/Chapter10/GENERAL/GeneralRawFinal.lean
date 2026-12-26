import AllBudgetConsumer
import RawGuardFinal
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

/-- Original GENERAL §1 equations (1) and (2) for every budget, every component
of the robust, maximal, or local relative openness locus, with one actual
raw weight for the entire gap error profile. No conditional guard remains. -/
theorem GENERAL_raw_component
    (m:ℕ) {S:Set (RawWeights m)}
    (hS:S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x:RawWeights m} (hx:x∈S) :
    ∃ G:Set (RawWeights m), IsOpen G ∧ IsPathConnected G ∧ G⊆connectedComponentIn S x ∧
      (∀ y∈outputClosure (rawMap m),∀ η>0,∃ θ∈G,profileDistance (rawMap m θ) y<η) ∧
      (∀ δ:Gap,sInf ((fun θ=>profile δ (rawMap m θ)) '' connectedComponentIn S x)=E m δ.val) :=
  general_all_budget_with_guard (fun _ hm=>actualGoodAmbient_guard hm) m hS hx

theorem GENERAL_raw_component_closed_outputs {m:ℕ} (hm:1≤m)
    {S:Set (RawWeights m)}
    (hS:S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x:RawWeights m} (hx:x∈S) :
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m false ∨
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m true ∨
    closure (rawMap m '' connectedComponentIn S x) = outputClosure (rawMap m) := by
  by_cases hlow:m=1∨m=2
  · exact LowGate.general_low_budget_closed_outputs hlow hS hx
  · exact actual_high_budget_closed_outputs (by omega) (actualGoodAmbient_guard (by omega)) hS hx

#print axioms GENERAL_raw_component
#print axioms GENERAL_raw_component_closed_outputs
end
end MF01.General

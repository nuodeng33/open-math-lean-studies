import OneGateSection
import TwoGateSection
import SheetNonempty
open Set Filter Topology Polynomial SignBudget
namespace MF01.General.LowGate
noncomputable section

/-- For budgets 1 and 2, the whole full-degree source is robust. The
finite sign sheets from GENERAL §7 therefore require no exclusions. -/
theorem lowFullDegree_robust {m : ℕ} (hm : m = 1 ∨ m = 2) :
    fullDegree m ⊆ robustLocus (rawMap m) := by
  rcases hm with rfl | rfl
  · exact oneFullDegree_robust
  · exact twoFullDegree_robust

theorem general_low_budget {m : ℕ} (hm : m = 1 ∨ m = 2)
    {S : Set (RawWeights m)}
    (hS : S = robustLocus (rawMap m) ∨ S = maximalLocus (rawMap m) ∨ S = openLocus (rawMap m))
    {x : RawWeights m} (hx : x∈S) :
    ∃ p : SignPattern m, IsOpen (patternSheet m p) ∧ IsPathConnected (patternSheet m p) ∧
      patternSheet m p ⊆ connectedComponentIn S x ∧
      (∀ y ∈ outputClosure (rawMap m), ∀ η > 0, ∃ θ ∈ patternSheet m p,
         profileDistance (rawMap m θ) y < η) ∧
      (∀ δ : Gap,
        sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn S x) = E m δ.val) := by
  have hm' : 1≤m := by omega
  exact actual_good_cells_consumer hm' (patternSheet m) (fun _ => Subset.rfl)
    (fun _ => subset_closure) (fun p => rawSignSheet_open m p.1 _ _)
    (patternSheet_pathConnected hm')
    (fun p => (rawSignSheet_subset_fullDegree _ p.1 _ _).trans (lowFullDegree_robust hm)) hS hx

theorem general_low_budget_closed_outputs {m : ℕ} (hm : m = 1 ∨ m = 2)
    {S : Set (RawWeights m)}
    (hS : S = robustLocus (rawMap m) ∨ S = maximalLocus (rawMap m) ∨ S = openLocus (rawMap m))
    {x : RawWeights m} (hx : x∈S) :
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m false ∨
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m true ∨
    closure (rawMap m '' connectedComponentIn S x) = outputClosure (rawMap m) := by
  have hm' : 1≤m := by omega
  apply actual_good_cells_closed_outputs (patternSheet m) (fun _ => Subset.rfl)
    (fun _ => subset_closure) (patternSheet_pathConnected hm') _ hx
  intro p
  have h : patternSheet m p ⊆ robustLocus (rawMap m) := (rawSignSheet_subset_fullDegree m p.1 (extendSign p.2.1) (extendSign p.2.2)).trans (lowFullDegree_robust hm)
  rcases hS with rfl | rfl | rfl
  · exact h
  · exact h.trans (robust_subset_maximal _)
  · exact h.trans (robust_subset_open _)

end
end MF01.General.LowGate

import GeneralRawFinal
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

/-- The actual fixed good set in the original component lies in the robust
locus even when the ambient component is selected from the maximal or local
openness locus. This records the explicit inclusion in GENERAL §1. -/
theorem GENERAL_raw_component_robust
    (m:ℕ) {S:Set (RawWeights m)}
    (hS:S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x:RawWeights m} (hx:x∈S) :
    ∃ G:Set (RawWeights m), IsOpen G ∧ IsPathConnected G ∧
      G⊆robustLocus (rawMap m) ∧ G⊆connectedComponentIn S x ∧
      (∀ y∈outputClosure (rawMap m),∀ η>0,∃ θ∈G,profileDistance (rawMap m θ) y<η) ∧
      (∀ δ:Gap,sInf ((fun θ=>profile δ (rawMap m θ)) '' connectedComponentIn S x)=E m δ.val) := by
  obtain ⟨G,hopen,hpath,hsub,happrox,hinf⟩ := GENERAL_raw_component m hS hx
  have hSO : S⊆openLocus (rawMap m) := by
    rcases hS with rfl|rfl|rfl
    · exact robust_subset_open _
    · exact maximal_subset_open _
    · exact Subset.rfl
  have hGR : G⊆robustLocus (rawMap m) := hopen.subset_interior_iff.mpr
    (hsub.trans ((connectedComponentIn_subset S x).trans hSO))
  exact ⟨G,hopen,hpath,hGR,hsub,happrox,hinf⟩

#print axioms GENERAL_raw_component_robust
end
end MF01.General

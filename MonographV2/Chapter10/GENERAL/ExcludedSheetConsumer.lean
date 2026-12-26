import SheetTransfer
import GateUnion
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section

lemma chartAmbient_dim {m : ℕ} (hm : 1≤m) : 2≤Module.finrank ℝ (ChartAmbient m) := by
  simp [ChartAmbient,Module.finrank_prod]
  omega

def excludedSheet {m : ℕ} {I : Type*} (W : I→Set (ChartAmbient m)) (p : SignPattern m) :
    Set (ChartAmbient m) := ambientPatternSheet m p \ ⋃ i,W i

theorem excludedSheet_properties {m : ℕ} (hm : 1≤m) {I : Type*} [Finite I]
    (W : I→Set (ChartAmbient m)) (hcl : ∀ i, IsClosed (W i))
    (hthin : ∀ i, HasThinCover (CodimTwo (ChartAmbient m)) (W i)) (p : SignPattern m) :
    IsOpen (excludedSheet W p) ∧ ambientPatternSheet m p⊆closure (excludedSheet W p) ∧
      IsPathConnected (excludedSheet W p) :=
  all_exclusions_dense_path hcl hthin (chartAmbient_dim hm)
    (ambientSheet_open m p.1 _ _) (ambientSheet_nonempty hm p.1 _ _) (ambientSheet_convex m p.1 _ _)

/-- Actual uniform sign-profile conclusion, with only the genuinely
geometric outstanding exclusion-cover and local-openness premises. -/
theorem actual_excluded_sheet_consumer {m : ℕ} (hm : 1≤m)
    {I : Type*} [Finite I] (W : I→Set (ChartAmbient m))
    (hcl : ∀ i, IsClosed (W i))
    (hthin : ∀ i, HasThinCover (CodimTwo (ChartAmbient m)) (W i))
    (hr : ∀ p, liftChartSet m (excludedSheet W p) ⊆ robustLocus (rawMap m))
    {S : Set (RawWeights m)}
    (hS : S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x : RawWeights m} (hx : x∈S) :
    ∃ p, IsOpen (liftChartSet m (excludedSheet W p)) ∧
      IsPathConnected (liftChartSet m (excludedSheet W p)) ∧
      liftChartSet m (excludedSheet W p) ⊆ connectedComponentIn S x ∧
      (∀ y ∈ outputClosure (rawMap m), ∀ η>0, ∃ θ∈liftChartSet m (excludedSheet W p),
        profileDistance (rawMap m θ) y < η) ∧
      (∀ δ : Gap, sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn S x) = E m δ.val) :=
  actual_ambient_good_consumer hm (excludedSheet W) (fun _ => sdiff_subset)
    (fun p => (excludedSheet_properties hm W hcl hthin p).2.1)
    (fun p => (excludedSheet_properties hm W hcl hthin p).1)
    (fun p => (excludedSheet_properties hm W hcl hthin p).2.2)
    hr hS hx

end
end MF01.General

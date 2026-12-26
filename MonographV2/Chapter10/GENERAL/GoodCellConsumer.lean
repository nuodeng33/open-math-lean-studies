import FiniteCells
import RawMain
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section

theorem actual_good_cells_dense {m : ℕ} (G : SignPattern m → Set (RawWeights m))
    (hd : ∀ p, patternSheet m p ⊆ closure (G p)) : Dense (⋃ p,G p) := by
  rw [dense_iff_closure_eq]
  apply eq_univ_of_univ_subset
  rw [← (patternSheets_dense m).closure_eq]
  apply closure_minimal _ isClosed_closure
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  exact closure_mono (subset_iUnion G p) (hd p hp)

/-- Once the actual excluded-set construction yields a dense open path-connected
robust subset in each actual sign sheet, no further sign-image or topological
assumptions are needed for GENERAL §7. -/
theorem actual_good_cells_consumer {m : ℕ} (hm : 1≤m)
    (G : SignPattern m → Set (RawWeights m))
    (hsubset : ∀ p, G p ⊆ patternSheet m p)
    (hd : ∀ p, patternSheet m p ⊆ closure (G p))
    (ho : ∀ p, IsOpen (G p)) (hc : ∀ p, IsPathConnected (G p))
    (hr : ∀ p, G p ⊆ robustLocus (rawMap m))
    {S : Set (RawWeights m)}
    (hS : S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x : RawWeights m} (hx : x∈S) :
    ∃ p, IsOpen (G p) ∧ IsPathConnected (G p) ∧ G p ⊆ connectedComponentIn S x ∧
      (∀ y ∈ outputClosure (rawMap m), ∀ η>0, ∃ θ∈G p,
        profileDistance (rawMap m θ) y < η) ∧
      (∀ δ : Gap, sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn S x) = E m δ.val) := by
  refine general_actual_raw_consumer hm G (fun p => p.1) hc ho (actual_good_cells_dense G hd) ?_ ?_ hS hx
  · intro w hw
    obtain ⟨p,hp⟩ := mem_iUnion.mp hw
    exact hr p hp
  · intro p
    exact dense_cell_closed_image m p.1 (extendSign p.2.1) (extendSign p.2.2) (G p) (hsubset p) (hd p)

theorem actual_good_cells_closed_outputs {m : ℕ}
    (G : SignPattern m → Set (RawWeights m))
    (hsubset : ∀ p, G p ⊆ patternSheet m p)
    (hd : ∀ p, patternSheet m p ⊆ closure (G p))
    (hc : ∀ p, IsPathConnected (G p))
    {S : Set (RawWeights m)} (hS : ∀ p, G p ⊆ S) {x : RawWeights m} (hx : x∈S) :
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m false ∨
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m true ∨
    closure (rawMap m '' connectedComponentIn S x) = outputClosure (rawMap m) := by
  refine general_actual_closed_outputs G (fun p => p.1) hc (actual_good_cells_dense G hd) ?_ ?_ hx
  · intro p
    exact dense_cell_closed_image m p.1 (extendSign p.2.1) (extendSign p.2.2) (G p) (hsubset p) (hd p)
  · intro w hw
    obtain ⟨p,hp⟩ := mem_iUnion.mp hw
    exact hS p hp

end
end MF01.General

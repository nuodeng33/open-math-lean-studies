import RawCompiler
open Set Filter Topology SignBudget
namespace MF01.General
noncomputable section

/-- Once the actual finite sign cells have dense union, continuity alone yields
the full closed output union, with no bounded output-limit lift assumption. -/
theorem rawSign_union_of_cells {m : ℕ} {ι : Type*} [Finite ι]
    (G : ι → Set (RawWeights m)) (sgn : ι → Bool)
    (hd : Dense (⋃ i,G i))
    (hcl : ∀ i, closure (rawMap m '' G i) = rawSignClosed m (sgn i)) :
    outputClosure (rawMap m) = rawSignClosed m false ∪ rawSignClosed m true := by
  have hclosed : IsClosed (rawSignClosed m false ∪ rawSignClosed m true) :=
    isClosed_closure.union isClosed_closure
  apply Subset.antisymm
  · apply closure_minimal _ hclosed
    rintro _ ⟨z,rfl⟩
    have hz : z ∈ closure (⋃ i,G i) := hd z
    rw [closure_iUnion_of_finite] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have ho : rawMap m z ∈ rawSignClosed m (sgn i) := by
      rw [←hcl i]
      exact image_closure_subset_closure_image (continuous_rawMap m) (mem_image_of_mem _ hi)
    cases h : sgn i
    · exact Or.inl (h ▸ ho)
    · exact Or.inr (h ▸ ho)
  · apply union_subset <;> exact closure_mono (fun _ h => h.1)

/-- GENERAL positive-budget final consumer, now in the original full padded
coefficient graph, with both raw-range and reflection/closed-output identities
proved internally. Remaining hypotheses are solely the actual sign-cell construction
and each sign cell's closed-image statement. -/
theorem general_actual_raw_consumer {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} [Finite ι] (G : ι → Set (RawWeights m)) (sgn : ι → Bool)
    (hc : ∀ i, IsPathConnected (G i)) (ho : ∀ i, IsOpen (G i))
    (hd : Dense (⋃ i,G i)) (hG : (⋃ i,G i) ⊆ robustLocus (rawMap m))
    (hcl : ∀ i, closure (rawMap m '' G i) = rawSignClosed m (sgn i))
    {S : Set (RawWeights m)}
    (hS : S = robustLocus (rawMap m) ∨ S = maximalLocus (rawMap m) ∨ S = openLocus (rawMap m))
    {x : RawWeights m} (hx : x ∈ S) :
    ∃ i, IsOpen (G i) ∧ IsPathConnected (G i) ∧ G i ⊆ connectedComponentIn S x ∧
      (∀ p ∈ outputClosure (rawMap m), ∀ η > 0, ∃ θ ∈ G i,
        profileDistance (rawMap m θ) p < η) ∧
      (∀ δ : Gap, sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn S x) = E m δ.val) :=
  general_component_profile_sup (rawMap m) G (rawSignClosed m) sgn hc ho hd hG
    (rawSign_union_of_cells G sgn hd hcl) hcl (rawSignClosed_reflect hm) (rawMap_range m) hS hx

theorem general_actual_closed_outputs {m : ℕ} {ι : Type*} [Finite ι]
    (G : ι → Set (RawWeights m)) (sgn : ι → Bool)
    (hc : ∀ i, IsPathConnected (G i)) (hd : Dense (⋃ i,G i))
    (hcl : ∀ i, closure (rawMap m '' G i) = rawSignClosed m (sgn i))
    {S : Set (RawWeights m)} (hS : (⋃ i,G i) ⊆ S) {x : RawWeights m} (hx : x ∈ S) :
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m false ∨
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m true ∨
    closure (rawMap m '' connectedComponentIn S x) = outputClosure (rawMap m) := by
  rw [rawSign_union_of_cells G sgn hd hcl]
  exact component_closed_outputs G (fun i => (hc i).isConnected) hd (rawMap m)
    (continuous_rawMap m) (rawSignClosed m) sgn hcl hS hx
end
end MF01.General

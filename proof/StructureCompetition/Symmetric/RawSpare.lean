module

public import StructureCompetition.Symmetric.RawThinErrors
public import StructureCompetition.Symmetric.Spare

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}




/-- Preserve raw parameters exactly, including the stored vector of a
slot whose weight is zero. -/
def rawPrepend (x : ℝ × (Fin n → 𝕜)) (P : Raw 𝕜 n m) : Raw 𝕜 n (m+1) :=
  Fin.cons x P

lemma continuous_rawPrepend (x : ℝ × (Fin n → 𝕜)) :
    Continuous (rawPrepend (m := m) x) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ j => exact continuous_apply j

lemma rawMap_succ (P : Raw 𝕜 n (m+1)) :
    rawMap P = (collapse P 0).val + rawMap (Fin.tail P) := by
  rw [rawMap, effMap_succ]; rfl

lemma rawMap_prepend (x : ℝ × (Fin n → 𝕜)) (P : Raw 𝕜 n m) :
    rawMap (rawPrepend x P) = (mkAtom x.1 x.2).val + rawMap P := by
  rw [rawMap_succ]; rfl

/-- If the tail already ranges densely over all outputs, freezing the
new slot still gives every relative neighborhood needed for openness. -/
theorem rawPrepend_robust (hm : n ≤ m) (x : ℝ × (Fin n → 𝕜))
    {A : Raw 𝕜 n m} (ha : A ∈ robustLocus rawMap) :
    rawPrepend x A ∈ robustLocus rawMap := by
  have hc : Continuous (fun B : Raw 𝕜 n (m+1) => Fin.tail B) :=
    continuous_pi fun i => continuous_apply i.succ
  have hU := (isOpen_robustLocus rawMap).preimage hc
  refine interior_maximal ?_ hU (show Fin.tail (rawPrepend x A) ∈ robustLocus _ from ha)
  intro P hp U hu
  have hv : rawPrepend (P 0) ⁻¹' U ∈ 𝓝 (Fin.tail P) :=
    (continuous_rawPrepend _).continuousAt.preimage_mem_nhds
      (by simpa only [rawPrepend, Fin.cons_self_tail] using hu)
  have h := robustLocus_subset_openLocus rawMap hp _ hv
  rw [closure_raw_range, rankLocus_univ hm, nhdsWithin_univ] at h
  rw [closure_raw_range, rankLocus_univ (by omega), nhdsWithin_univ, rawMap_succ]
  have him := (Homeomorph.addLeft (collapse P 0).val).isOpenMap.image_mem_nhds h
  apply mem_of_superset him
  rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
  exact ⟨rawPrepend (P 0) B,hB,rawMap_prepend _ _⟩

/-- Every component at a budget at least the ambient dimension can
be embedded into one at the next budget without losing any closed output. -/
theorem raw_component_step (hm : n ≤ m)
    (c : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m)))) :
    ∃ d, rawOutputs 𝕜 n m c ⊆ rawOutputs 𝕜 n (m+1) d := by
  let x : ℝ × (Fin n → 𝕜) := (0,0)
  have hc := (isConnected_componentSet _ c).image _ (continuous_rawPrepend x).continuousOn
  have hs : rawPrepend x '' componentSet rawMap c ⊆ robustLocus rawMap := by
    rintro _ ⟨A,hA,rfl⟩
    exact rawPrepend_robust hm x (componentSet_subset_robustLocus _ _ hA)
  obtain ⟨d,hd⟩ := connected_subset_robustLocus_subset_component rawMap hc hs
  refine ⟨d,closure_mono ?_⟩
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_,hd ⟨A,hA,rfl⟩, by simp [rawMap_prepend, x]⟩

lemma raw_full_component_monotone (h : n ≤ m)
    (h0 : ∃ c, rawOutputs 𝕜 n n c = Set.univ) :
    ∃ d, rawOutputs 𝕜 n m d = Set.univ := by
  induction m, h using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := raw_component_step hk c
    exact ⟨d,Set.eq_univ_of_forall (fun Y => hd (by rw [hc]; trivial))⟩

end StructureCompetition.RankOneAtom

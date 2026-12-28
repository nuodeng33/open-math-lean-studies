import SupportLocus

/-! Finite families of outputs model the score on the entire incidence space.
Only the values of the subspace map must be finite. Its domain can vary continuously.
-/
open StructureCompetition Set Filter Topology Module
noncomputable section
namespace SupportChoice
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {B : Type} [TopologicalSpace B]

variable [FiniteDimensional ℂ H] (U : B → Submodule ℂ H)

theorem realize (hf : (range U).Finite) (b : B) :
    ∃ C : Set (Pts U), IsConnected C ∧ C ⊆ robustLocus (out U) ∧
      (U b : Set H) ⊆ closure (out U '' C) := by
  obtain ⟨W,hb,⟨c,rfl⟩,hm⟩ := hf.exists_le_maximal (mem_range_self b)
  have hn : ∀ W ∈ others U c, ¬ U c ≤ W := by
    rintro W ⟨hW,hne⟩ h
    exact hne (le_antisymm (hm hW h) h)
  let G := clean (U c) (others U c)
  have hd : Dense G := clean_dense (others_finite U hf c) hn
  have hG : IsConnected G := ⟨hd.nonempty,clean_preconnected (others_finite U hf c)⟩
  refine ⟨fixedRow U c '' G,hG.image _ (fixed_cont U c).continuousOn,clean_robust U hf c,?_⟩
  intro x hx
  rw [image_image]
  apply image_closure_subset_closure_image ((out_cont U).comp (fixed_cont U c))
  exact ⟨⟨x,hb hx⟩, hd _,rfl⟩

def rows (b : B) : Set H := U b

theorem score [Nonempty B] (hu : Upper U) (hf : (range U).Finite)
    {A : Type} (strats : A → Set (Pts U)) (hc : ∀ a, IsConnected (strats a))
    (hop : ∀ a, strats a ⊆ openLocus (out U))
    (hconn : ∀ C, IsConnected C → C ⊆ robustLocus (out U) → ∃ a, C ⊆ strats a)
    {K : Set H} (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : j ≥ 1) :
    W (fun a => out U '' strats a) K j = W (rows U) K j := by
  have hr (b : B) : ∃ a, rows U b ⊆ closure (out U '' strats a) := by
    obtain ⟨C, hC, hs, hx⟩ := realize U hf b
    obtain ⟨a,ha⟩ := hconn C hC hs
    exact ⟨a,hx.trans (closure_mono (image_mono ha))⟩
  have : Nonempty A := ⟨(hr (Classical.arbitrary B)).choose⟩
  apply le_antisymm
  · apply W_le_of_domination _ _ hK hne (fun b => ⟨0,(U b).zero_mem⟩) _ hj
    intro b
    obtain ⟨a,ha⟩ := hr b
    exact ⟨a,closure_minimal ha isClosed_closure⟩
  · apply W_le_of_domination _ _ hK hne (fun a => (hc a).nonempty.image _) _ hj
    intro a
    obtain ⟨b,hb⟩ := open_constant U hu (hc a) (hop a)
    exact ⟨b, closure_mono hb⟩

theorem robust_score [Nonempty B] (hu : Upper U) (hf : (range U).Finite)
    {K : Set H} (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : j ≥ 1) :
    W_R (out U) K j = W (rows U) K j :=
  score U hu hf (componentSet _) (isConnected_componentSet _)
    (fun a => (componentSet_subset_robustLocus _ a).trans (robustLocus_subset_openLocus _))
    (fun _ hC hs => connected_subset_robustLocus_subset_component _ hC hs) hK hne hj

theorem stable_score [Nonempty B] (hu : Upper U) (hf : (range U).Finite)
    {K : Set H} (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : j ≥ 1) :
    W_M (out U) K j = W (rows U) K j :=
  score U hu hf (stableComponentSet _) (isConnected_stableComponentSet _)
    (fun a => (stableComponentSet_subset_stableCore _ a).trans (stableCore_subset_openLocus _))
    (fun _ hC hs => (connected_subset_stableCore_subset_component _ hC
      (hs.trans (robustLocus_subset_stableCore _))).exists) hK hne hj

/-- The subspace score is attained for the original incidence and gives both
lower bounds for every continuous surjective presentation with strategies. -/
theorem minimum [Nonempty B] (hu : Upper U) (hf : (range U).Finite)
    {K : Set H} (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : j ≥ 1) :
    W_R (out U) K j = W (rows U) K j ∧ W_M (out U) K j = W (rows U) K j ∧
    ∀ (D : Type) [TopologicalSpace D] (q : D → Pts U),
      Continuous q → Function.Surjective q →
      (Nonempty (ConnectedComponents (robustLocus (out U ∘ q))) →
         W (rows U) K j ≤ W_R (out U ∘ q) K j) ∧
      (Nonempty (ConnectedComponents (stableCore (out U ∘ q))) →
         W (rows U) K j ≤ W_M (out U ∘ q) K j) := by
  refine ⟨robust_score U hu hf hK hne hj,stable_score U hu hf hK hne hj,?_⟩
  obtain ⟨C, hc, hs, -⟩ := realize U hf (Classical.arbitrary B)
  obtain ⟨x,hx⟩ := hc.nonempty
  let point : stableCore (out U) := ⟨x,robustLocus_subset_stableCore _ (hs hx)⟩
  have : Nonempty (ConnectedComponents (stableCore (out U))) := ⟨ConnectedComponents.mk point⟩
  obtain ⟨lowerR,lowerM,-⟩ := theorem1_simultaneous_minimum (out U)
  intro D _ q hc' hq
  rw [← stable_score U hu hf hK hne hj]
  constructor
  · intro hn
    exact lowerR D q hc' hq hK hne j hj
  · intro hn
    exact lowerM D q hc' hq hK hne j hj

end SupportChoice

module

public import StructureCompetition.Angular.ProductCore

/-! An indexed description of connected components and its uniqueness, applied to both chapter-seven rules. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P X I J : Type*} [TopologicalSpace P] [TopologicalSpace X]

structure ComponentsOf (A : Set P) (B : I → Set P) : Prop where
  inside : ∀ i, B i ⊆ A
  connected : ∀ i, IsConnected (B i)
  contains : ∀ s, IsConnected s → s⊆A → ∃ i, s⊆B i
  separate : ∀ i j, i≠j → Disjoint (B i) (B j)

theorem stable_components (f : P → X) :
    ComponentsOf (stableCore f) (stableComponentSet f) :=
  ⟨stableComponentSet_subset_stableCore f,isConnected_stableComponentSet f,
    fun _ h s => (connected_subset_stableCore_subset_component f h s).exists,
    fun _ _ h => stableComponentSet_disjoint_of_ne f h⟩

theorem robust_components (f : P → X) :
    ComponentsOf (robustLocus f) (componentSet f) :=
  ⟨componentSet_subset_robustLocus f,isConnected_componentSet f,
    fun _ h s => connected_subset_robustLocus_subset_component f h s,
    fun _ _ h => componentSet_disjoint_of_ne f h⟩

namespace ComponentsOf
variable {A : Set P} {B : I → Set P} {D : J → Set P}

theorem le_index (h : ComponentsOf A B) {i j : I} (hs : B i⊆B j) : i=j := by
  by_contra hn
  obtain ⟨p,hp⟩ := (h.connected i).nonempty
  exact Set.disjoint_left.mp (h.separate i j hn) hp (hs hp)

theorem injection (h : ComponentsOf A B) : Function.Injective B :=
  fun _ _ he => h.le_index he.subset

theorem match_index (h : ComponentsOf A B) (k : ComponentsOf A D) (i : I) :
    ∃ j, B i=D j := by
  obtain ⟨j,hj⟩ := k.contains _ (h.connected i) (h.inside i)
  obtain ⟨i',hi⟩ := h.contains _ (k.connected j) (k.inside j)
  obtain rfl := h.le_index (hj.trans hi)
  exact ⟨j,Set.Subset.antisymm hj hi⟩

theorem matching (h : ComponentsOf A B) (k : ComponentsOf A D) :
    ∃ e : I ≃ J, ∀ i, B i=D (e i) := by
  choose f hf using h.match_index k
  choose g hg using k.match_index h
  exact ⟨⟨f,g,(fun i => h.injection ((hf i).trans (hg _)).symm),
    fun j => k.injection ((hg j).trans (hf _)).symm⟩,hf⟩

end ComponentsOf

end
end StructureCompetition.Angular

import MenuFrame

/-! The robust and stable connected components are exactly the labels. -/

open StructureCompetition Set Topology
noncomputable section
namespace PeriodMenu
variable {J H : Type} [NormedAddCommGroup H]
  [TopologicalSpace J] [DiscreteTopology J]

theorem out_cont (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j)) :
    Continuous (out a) :=
  continuous_prod_of_discrete_left.mpr fun j => cont_frame a ha (a j) (ha j)

omit [DiscreteTopology J] in
theorem slice_connected (j : J) : IsConnected (slice j) :=
  isConnected_range (continuous_const.prodMk continuous_id)

theorem one_slice {S : Set (J × unitInterval)} (hS : IsConnected S) :
    ∃ j : J, S ⊆ slice j := by
  obtain ⟨⟨j,t⟩,ht⟩ := hS.nonempty
  have h := (hS.isPreconnected.image Prod.fst continuous_fst.continuousOn).subsingleton
  refine ⟨j,?_⟩
  rintro ⟨k,u⟩ hu
  have he : j = k := h ⟨_,ht,rfl⟩ ⟨_,hu,rfl⟩
  exact ⟨u,Prod.ext he rfl⟩

variable [Fintype J]

theorem out_closed (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) :
    IsClosedEmbedding (out a) :=
  (out_cont a ha).isClosedEmbedding (out_injective a sep)

theorem robust_all (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) :
    robustLocus (out a) = univ := by
  have h := out_closed a ha sep
  have e : openLocus (out a) = univ := by
    apply eq_univ_of_forall
    intro x U hU
    rw [h.isClosed_range.closure_eq, ← h.isEmbedding.map_nhds_eq]
    exact Filter.image_mem_map hU
  rw [robustLocus,e,interior_univ]

theorem stable_all (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) :
    stableCore (out a) = univ := by
  apply eq_univ_of_forall
  intro x
  apply robustLocus_subset_stableCore
  rw [robust_all a ha sep]
  exact mem_univ x

omit [Fintype J] in
/-- An abstract partition with the two relevant connectedness properties. -/
theorem label_of_part {I : Type} (pieces : I → Set (J × unitInterval))
    (hc : ∀ i, IsConnected (pieces i))
    (full : ∀ S, IsConnected S → ∃ i, S ⊆ pieces i)
    (apart : ∀ i j, (pieces i ∩ pieces j).Nonempty → i = j) (i : I) :
    ∃ j : J, pieces i = slice j := by
  obtain ⟨j,hj⟩ := one_slice (hc i)
  obtain ⟨k,hk⟩ := full _ (slice_connected j)
  obtain ⟨x,hx⟩ := (hc i).nonempty
  have e : i = k := apart i k ⟨x,hx,hk (hj hx)⟩
  subst k
  exact ⟨j,Subset.antisymm hj hk⟩

theorem robust_label (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t)
    (i : ConnectedComponents (robustLocus (out a))) :
    ∃ j : J, componentSet (out a) i = slice j := by
  apply label_of_part _ (isConnected_componentSet _) _ _ i
  · intro S hs
    apply connected_subset_robustLocus_subset_component _ hs
    rw [robust_all a ha sep]
    exact subset_univ _
  · intro k l hkl
    by_contra hne
    exact not_disjoint_iff_nonempty_inter.mpr hkl (componentSet_disjoint_of_ne _ hne)

theorem stable_label (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t)
    (i : ConnectedComponents (stableCore (out a))) :
    ∃ j : J, stableComponentSet (out a) i = slice j := by
  apply label_of_part _ (isConnected_stableComponentSet _) _ _ i
  · intro S hs
    refine (connected_subset_stableCore_subset_component _ hs ?_).exists
    rw [stable_all a ha sep]
    exact subset_univ _
  · intro k l hkl
    obtain ⟨x,hx,hx'⟩ := hkl
    obtain ⟨c,_,hc⟩ := connected_subset_stableCore_subset_component (out a)
      (isConnected_singleton (x := x)) (singleton_subset_iff.mpr
      (stableComponentSet_subset_stableCore _ _ hx))
    exact (hc k (singleton_subset_iff.mpr hx)).trans (hc l (singleton_subset_iff.mpr hx')).symm

end PeriodMenu

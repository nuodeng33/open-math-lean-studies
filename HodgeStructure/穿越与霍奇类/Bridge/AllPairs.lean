import PairPath

/-!
# All complementary orthogonal projections

This uses every subspace, not just a picked representative of each dimension.
All theorems are independent of the geometric construction of the input pair.
-/
open StructureCompetition Set Filter Topology Module
open scoped InnerProductSpace
noncomputable section
namespace PairExtension

theorem value_mono {X : Type} [PseudoMetricSpace X] {A : Type} [Nonempty A]
    (S : A → Set X) {K L : Set X} (hk : IsCompact K) (hne : K.Nonempty) (hl : IsCompact L)
    (hi : K ⊆ L) {l : ℕ} (ht : 1 ≤ l) : W S K l ≤ W S L l := by
  apply le_csInf (W_set_nonempty S L ht)
  rintro _ ⟨T,hT,hc,rfl⟩
  refine (W_le_menuErr S hk hne T hT hc).trans ?_
  apply (menuErr_le_iff S hne _ hT _ hk).mpr
  exact fun _ hx => menuPointErr_le_menuErr S hl T hT (hi hx)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

theorem covers_same_dim {V W : Submodule ℂ H} (h : finrank ℂ V = finrank ℂ W)
    {c : ConnectedComponents (robustLocus (output (H := H)))}
    (hv : picked V ∈ componentSet output c) : picked W ∈ componentSet output c := by
  obtain ⟨A,ha,hi,hv',hw'⟩ := same_walk h
  obtain ⟨d, hd⟩ := connected_subset_robustLocus_subset_component _ ha hi
  have he : c = d := by
    by_contra hn
    exact Set.disjoint_left.mp (componentSet_disjoint_of_ne _ hn) hv (hd hv')
  rw [he]
  exact hd hw'

theorem all_upper (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (l : ℕ) (hl : 1 ≤ l) :
    W_R (output (H := H)) (allTests H) l ≤ if l ≤ finrank ℂ H then 1 else 0 := by
  classical
  let f := output (H := H)
  let S := fun c => f '' componentSet f c
  have every (V : Submodule ℂ H) : ∃ a, picked V ∈ componentSet f a :=
    Set.mem_iUnion.mp ((iUnion_componentSet f).symm ▸ selected V)
  have hk := compact_all H
  have hn := test_nonempty H
  change W S (allTests H) l ≤ _
  split_ifs with hs
  · obtain ⟨a,ha⟩ := every ⊥
    have hn' := Finset.singleton_nonempty a
    refine (W_le_menuErr S hk hn {a} hn' (by simpa using hl)).trans ?_
    apply (menuErr_le_iff S hn _ hn' _ hk).mpr
    rintro _ ⟨V,rfl⟩
    apply (Finset.inf'_le _ (Finset.mem_singleton_self a) :
        menuPointErr S {a} hn' (sample V) ≤ strategyErr S a (sample V)).trans
    rw [strategyErr_eq_infDist_S]
    exact (Metric.infDist_le_dist_of_mem
      (show sample ⊥ ∈ S a from ⟨picked ⊥,ha,rfl⟩)).trans (p_dist V)
  · choose a ha using every
    let g := fun i : Index H => a (spaces H i)
    let T := Finset.univ.image g
    have hT : T.Nonempty := Finset.univ_nonempty.image _
    have hT' : T.card ≤ l := by
      apply Finset.card_image_le.trans
      simp only [Finset.card_univ, Index, Fintype.card_fin]
      omega
    refine (W_le_menuErr S hk hn T hT hT').trans ?_
    apply (menuErr_le_iff S hn _ hT _ hk).mpr
    rintro _ ⟨V,rfl⟩
    let i : Index H := ⟨finrank ℂ V,Nat.lt_succ_of_le V.finrank_le⟩
    have he : finrank ℂ (spaces H i) = finrank ℂ V := dim_spaces i
    have hw := covers_same_dim he (ha _)
    have ht : g i ∈ T := Finset.mem_image_of_mem g (Finset.mem_univ i)
    apply (Finset.inf'_le _ ht :
        menuPointErr S T hT (sample V) ≤ strategyErr S (g i) (sample V)).trans
    rw [strategyErr_eq_infDist_S]
    exact (Metric.infDist_le_dist_of_mem
      (show sample V ∈ S (g i) from ⟨picked V, hw, rfl⟩)).trans (dist_self _).le

theorem all_values (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (l : ℕ) (hl : 1 ≤ l) :
    let f := output (H := H)
    let w : ℝ := if l ≤ finrank ℂ H then 1 else 0
    W_R f (allTests H) l = w ∧ W_M f (allTests H) l = w := by
  let f := output (H := H)
  let point : robustLocus f := ⟨picked ⊥,selected ⊥⟩
  let point' : stableCore f := ⟨point.val, robustLocus_subset_stableCore f point.property⟩
  let : Nonempty (ConnectedComponents (stableCore f)) := ⟨ConnectedComponents.mk point'⟩
  let : Nonempty (ConnectedComponents (robustLocus (f ∘ id))) := ⟨ConnectedComponents.mk point⟩
  have lo : W_M f (targets H) l ≤ W_M f (allTests H) l :=
    value_mono (fun c => f '' stableComponentSet f c) (target_compact H)
      (target_nonempty H) (compact_all H) (by
        rintro _ ⟨i,rfl⟩
        exact Set.mem_range_self (spaces H i)) hl
  have mid : W_M f (allTests H) l ≤ W_R f (allTests H) l :=
    W_M_le_W_R_comp f (q := id) continuous_id Function.surjective_id
      (compact_all H) (test_nonempty H) hl
  rw [stable_price H l hl] at lo
  have up := all_upper H l hl
  exact ⟨le_antisymm up (lo.trans mid),le_antisymm (mid.trans up) lo⟩

theorem all_zero (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] :
    W_inf_target (output (H := H)) (allTests H) = 0 := by
  unfold W_inf_target
  have e : (fun x => Metric.infDist x (closure (Set.range (output (H := H))))) ''
      allTests H = {0} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨V,rfl⟩,rfl⟩
      apply Set.mem_singleton_iff.mpr
      have hx : sample V ∈ closure (Set.range output) :=
        subset_closure ⟨picked V,rfl⟩
      exact le_antisymm ((Metric.infDist_le_dist_of_mem hx).trans (dist_self _).le)
        Metric.infDist_nonneg
    · obtain ⟨x,hx⟩ := test_nonempty H
      obtain ⟨V,hi⟩ := hx
      subst x
      exact Set.singleton_subset_iff.mpr
        ⟨sample V, Set.mem_range_self V, le_antisymm
          ((Metric.infDist_le_dist_of_mem
            (subset_closure (Set.mem_range_self (picked V)))).trans
            (dist_self _).le) Metric.infDist_nonneg⟩
  rw [e,csSup_singleton]

/-- Call the simultaneous minimum theorem from the monograph.
    It only needs continuity, surjectivity and a nonempty locus for the requested score. -/
theorem all_simultaneous (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (l : ℕ) (hl : 1 ≤ l) :
    let f := output (H := H)
    let w : ℝ := if l ≤ finrank ℂ H then 1 else 0
    W_R f (allTests H) l = w ∧ W_M f (allTests H) l = w ∧
    W_inf_target f (allTests H) = 0 ∧
    ∀ (D : Type) [TopologicalSpace D] (q : D → Data H),
      Continuous q → Function.Surjective q →
      (Nonempty (ConnectedComponents (robustLocus (f ∘ q))) →
         w ≤ W_R (f ∘ q) (allTests H) l) ∧
      (Nonempty (ConnectedComponents (stableCore (f ∘ q))) →
         w ≤ W_M (f ∘ q) (allTests H) l) := by
  dsimp only
  refine ⟨(all_values H l hl).1, (all_values H l hl).2, all_zero H, ?_⟩
  let point : stableCore (output (H := H)) :=
    ⟨picked ⊥,robustLocus_subset_stableCore output (selected ⊥)⟩
  let : Nonempty (ConnectedComponents (stableCore (output (H := H)))) :=
    ⟨ConnectedComponents.mk point⟩
  obtain ⟨lowerR,lowerM,-⟩ := theorem1_simultaneous_minimum (output (H := H))
  intro D _ q hc hs
  rw [← (all_values H l hl).2]
  constructor
  · intro hn
    exact lowerR D q hc hs (compact_all H) (test_nonempty H) l hl
  · intro hn
    exact lowerM D q hc hs (compact_all H) (test_nonempty H) l hl

end PairExtension

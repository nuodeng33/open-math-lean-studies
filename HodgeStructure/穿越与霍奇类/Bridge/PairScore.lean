import PairSpace

/-!
# Exact precommitment cost for matrix pairs

The test contains one complementary projection pair of each dimension.
The effective data include a maximal rectangle of independent substitutions.
-/
open StructureCompetition Set Filter Topology Module
open scoped InnerProductSpace
noncomputable section
namespace PairExtension

section Scores

variable {X : Type} [PseudoMetricSpace X] {I : Type} [Fintype I] [Nonempty I] {A : Type}

theorem finite_score (S : A → Set X) (t : I → X)
    (hne : ∀ a, (S a).Nonempty)
    (covers : ∀ i, ∃ a, t i ∈ S a)
    (unit : ∃ a, ∃ x ∈ S a, ∀ i, dist (t i) x ≤ 1)
    (unique : ∀ a i j, strategyErr S a (t i) < 1 → strategyErr S a (t j) < 1 → i = j)
    (l : ℕ) (hl : 1 ≤ l) :
    W S (Set.range t) l = if l < Fintype.card I then 1 else 0 := by
  classical
  have hk := (Set.finite_range t).isCompact
  have hn := Set.range_nonempty t
  obtain ⟨a,x,hx,h1⟩ := unit
  let : Nonempty A := ⟨a⟩
  split_ifs with hl'
  · refine (le_antisymm ?_ ?_).symm
    · apply le_csInf (W_set_nonempty S _ hl)
      rintro r ⟨T,hnT,hc,rfl⟩
      by_contra! he
      have h : ∀ i, ∃ b : T, strategyErr S b.val (t i) < 1 := by
        intro i
        have hw := lt_of_le_of_lt (menuPointErr_le_menuErr S hk T hnT
          (Set.mem_range_self i)) he
        obtain ⟨c,hc',hc''⟩ := Finset.exists_mem_eq_inf' hnT (fun c => strategyErr S c (t i))
        unfold menuPointErr at hw
        exact ⟨⟨c,hc'⟩, hc'' ▸ hw⟩
      choose f hf using h
      have hinj : Function.Injective f := by
        intro i j hij
        exact unique (f i).val i j (hf i) (hij.symm ▸ hf j)
      have hi := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_coe] at hi
      omega
    · have hm := Finset.singleton_nonempty a
      refine (W_le_menuErr S hk hn {a} hm (by simpa using hl)).trans ?_
      apply (menuErr_le_iff S hn _ hm _ hk).mpr
      rintro _ ⟨i,rfl⟩
      apply (Finset.inf'_le _ (Finset.mem_singleton_self a) :
        menuPointErr S {a} hm (t i) ≤ strategyErr S a (t i)).trans
      rw [strategyErr_eq_infDist_S]
      exact (Metric.infDist_le_dist_of_mem hx).trans (h1 i)
  · refine le_antisymm ?_ ((W_inf_nonneg S hk hn).trans (W_inf_le_W S hk hn hne hl))
    choose f hf using covers
    let T := Finset.univ.image f
    have hT : T.Nonempty := Finset.univ_nonempty.image _
    have hT' : T.card ≤ l := Finset.card_image_le.trans (by simpa using (not_lt.mp hl'))
    refine (W_le_menuErr S hk hn T hT hT').trans ?_
    apply (menuErr_le_iff S hn _ hT _ hk).mpr
    rintro _ ⟨i,rfl⟩
    have hfi : f i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    apply (Finset.inf'_le _ hfi :
        menuPointErr S T hT (t i) ≤ strategyErr S (f i) (t i)).trans
    rw [strategyErr_eq_infDist_S]
    exact (Metric.infDist_le_dist_of_mem (hf i)).trans (dist_self _).le

end Scores

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

abbrev Index (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Fin (finrank ℂ H + 1)

def spaces (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (i : Index H) : Submodule ℂ H :=
  (subspace_at (H := H) (Nat.lt_succ_iff.mp i.isLt)).choose

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem dim_spaces (i : Index H) : finrank ℂ (spaces H i) = i.val :=
  (subspace_at (H := H) (Nat.lt_succ_iff.mp i.isLt)).choose_spec

def targets (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] := Set.range (fun i : Index H => sample (spaces H i))

omit [CompleteSpace H] in
theorem p_dist (V : Submodule ℂ H) :
    dist (sample V) (sample ⊥) ≤ 1 := by
  simp [sample, dist_eq_norm, V.starProjection_norm_le]

theorem component_price {A : Type} (U : A → Set (Data H))
    (conn : ∀ a, IsConnected (U a))
    (incl : robustLocus (output (H := H)) ⊆ ⋃ a, U a)
    (l : ℕ) (hl : 1 ≤ l) :
    W (fun a => output '' U a) (targets H) l = if l ≤ finrank ℂ H then 1 else 0 := by
  let S (a : A) := output '' U a
  have cov (V : Submodule ℂ H) : ∃ a, sample V ∈ S a := by
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (incl (selected V))
    exact ⟨a,picked V,ha,rfl⟩
  have ne (a : A) : (S a).Nonempty := (conn a).nonempty.image _
  have bnd (a : A) (i : Index H) (hi : strategyErr S a (sample (spaces H i)) < 1) :
      ∃ x ∈ U a, level x = i.val := by
    by_contra! h
    rw [strategyErr_eq_infDist_S] at hi
    apply (not_le.mpr hi) ((Metric.le_infDist (ne a)).mpr ?_)
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_not_gt fun hlt => h x hx ((level_forced hlt).trans (dim_spaces i))
  have hp : ∃ a, ∃ x ∈ S a, ∀ i : Index H, dist (sample (spaces H i)) x ≤ 1 := by
    obtain ⟨a, ha⟩ := cov ⊥
    exact ⟨a, sample ⊥, ha, fun _ => p_dist _⟩
  have h := finite_score S (fun i : Index H => sample (spaces H i)) ne
    (fun i => cov (spaces H i)) hp (fun a i j hi hj => by
      obtain ⟨x,hx,hxi⟩ := bnd a i hi
      obtain ⟨y,hy,hyj⟩ := bnd a j hj
      exact Fin.ext (hxi.symm.trans
        (((conn a).isPreconnected.constant level_cont.continuousOn hx hy).trans hyj))) l hl
  simpa only [S, targets, Index, Fintype.card_fin, Nat.lt_succ_iff] using h

theorem stable_price (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (l : ℕ) (hl : 1 ≤ l) :
    W_M (output (H := H)) (targets H) l = if l ≤ finrank ℂ H then 1 else 0 :=
  component_price _ (isConnected_stableComponentSet _)
    (by rw [iUnion_stableComponentSet]; exact robustLocus_subset_stableCore _) l hl

theorem robust_price (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (l : ℕ) (hl : 1 ≤ l) :
    W_R (output (H := H)) (targets H) l = if l ≤ finrank ℂ H then 1 else 0 :=
  component_price _ (isConnected_componentSet _)
    (by rw [iUnion_componentSet]) l hl

omit [CompleteSpace H] in
theorem target_compact (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : IsCompact (targets H) :=
  (Set.finite_range _).isCompact

omit [CompleteSpace H] in
theorem target_nonempty (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : (targets H).Nonempty :=
  Set.range_nonempty _

theorem adaptive_zero (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] :
    W_inf_target (output (H := H)) (targets H) = 0 := by
  unfold W_inf_target
  have e : (fun x => Metric.infDist x (closure (Set.range (output (H := H))))) ''
      targets H = {0} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      apply Set.mem_singleton_iff.mpr
      have hx : sample (spaces H i) ∈ closure (Set.range output) :=
        subset_closure ⟨picked (spaces H i),rfl⟩
      exact le_antisymm ((Metric.infDist_le_dist_of_mem hx).trans (dist_self _).le)
        Metric.infDist_nonneg
    · obtain ⟨x,hx⟩ := target_nonempty H
      obtain ⟨i,hi⟩ := hx
      subst x
      exact Set.singleton_subset_iff.mpr
        ⟨sample (spaces H i), Set.mem_range_self i, le_antisymm
          ((Metric.infDist_le_dist_of_mem
            (subset_closure (Set.mem_range_self (picked (spaces H i))))).trans
            (dist_self _).le) Metric.infDist_nonneg⟩
  rw [e,csSup_singleton]

/-- Call the simultaneous minimum theorem from the monograph.
    It only needs continuity, surjectivity and a nonempty locus for the requested score. -/
theorem simultaneous (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (l : ℕ) (hl : 1 ≤ l) :
    let f := output (H := H)
    let w : ℝ := if l ≤ finrank ℂ H then 1 else 0
    W_R f (targets H) l = w ∧ W_M f (targets H) l = w ∧
    W_inf_target f (targets H) = 0 ∧
    ∀ (D : Type) [TopologicalSpace D] (q : D → Data H),
      Continuous q → Function.Surjective q →
      (Nonempty (ConnectedComponents (robustLocus (f ∘ q))) →
         w ≤ W_R (f ∘ q) (targets H) l) ∧
      (Nonempty (ConnectedComponents (stableCore (f ∘ q))) →
         w ≤ W_M (f ∘ q) (targets H) l) := by
  dsimp only
  refine ⟨robust_price H l hl, stable_price H l hl, adaptive_zero H, ?_⟩
  let point : stableCore (output (H := H)) :=
    ⟨picked ⊥,robustLocus_subset_stableCore output (selected ⊥)⟩
  let : Nonempty (ConnectedComponents (stableCore (output (H := H)))) :=
    ⟨ConnectedComponents.mk point⟩
  obtain ⟨lowerR,lowerM,-⟩ := theorem1_simultaneous_minimum (output (H := H))
  intro D _ q hc hs
  rw [← stable_price H l hl]
  constructor
  · intro hn
    exact lowerR D q hc hs (target_compact H) (target_nonempty H) l hl
  · intro hn
    exact lowerM D q hc hs (target_compact H) (target_nonempty H) l hl

end PairExtension

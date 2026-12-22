module

public import StructureCompetition.Symmetric.RawThinErrors

/-!
# Components of the raw model in strict codimension

One spare ambient direction lets two frames synchronize one column
at a time, with both endpoints equal as vectors. This gives a bijection
of actual components under collapse, preserving even their exact images.
-/

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

def rawWordFiber (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (s : Fin m → Bool) :=
  {P : Raw 𝕜 n m | P ∈ robustLocus rawMap ∧ word (collapse P) = s}

theorem rawWordFiber_eq_preimage (h2 : 2 ≤ m) (hm : m < n) (s : Fin m → Bool) :
    rawWordFiber 𝕜 n s = collapse ⁻¹' wordFiber 𝕜 n s := by
  ext P
  exact and_congr_left' (raw_thin_robust_iff_collapse h2 hm P)

theorem rawWordFiber_image (h2 : 2 ≤ m) (hm : m < n) (s : Fin m → Bool) :
    collapse '' rawWordFiber 𝕜 n s = wordFiber 𝕜 n s := by
  rw [rawWordFiber_eq_preimage h2 hm]
  exact Set.image_preimage_eq _ collapse_surjective

theorem rawWordFiber_nonempty (h2 : 2 ≤ m) (hm : m < n) (s : Fin m → Bool) :
    (rawWordFiber 𝕜 n s).Nonempty := by
  have h := wordFiber_nonempty (𝕜 := 𝕜) h2 hm.le s
  rw [← rawWordFiber_image h2 hm] at h
  exact h.of_image

theorem raw_word_constant (h2 : 2 ≤ m) (hm : m < n) {S : Set (Raw 𝕜 n m)}
    (hc : IsPreconnected S) (hs : S ⊆ robustLocus rawMap)
    {P Q : Raw 𝕜 n m} (hp : P ∈ S) (hq : Q ∈ S) :
    word (collapse P) = word (collapse Q) := by
  refine word_constant h2 hm.le (hc.image collapse continuous_collapse.continuousOn)
    ?_ (Set.mem_image_of_mem _ hp) (Set.mem_image_of_mem _ hq)
  rintro _ ⟨R,hr,rfl⟩
  exact (raw_thin_robust_iff_collapse h2 hm R).mp (hs hr)

private lemma raw_segment {V : Fin m → Fin n → 𝕜} (hv : LinearIndependent 𝕜 V)
    (i : Fin m) {w : Fin n → 𝕜} (hw : w ∉ Submodule.span 𝕜 (Set.range V)) (t : ℝ) :
    LinearIndependent 𝕜 (Function.update V i ((1 - t) • V i + t • w)) := by
  by_cases ht : t = 0
  · simpa [ht] using hv
  apply replace_independent hv i
  let S := Submodule.span 𝕜 (Set.range V)
  intro h
  have h' : (1 - t) • V i + t • w ∈ S :=
    Submodule.span_mono (Set.image_subset_range _ _) h
  exact hw ((S.smul_mem_iff ht).mp ((S.add_mem_iff_right (S.smul_of_tower_mem _
    (Submodule.subset_span (Set.mem_range_self i)))).mp h'))

private lemma raw_segment_weight {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : 0 < a ↔ 0 < b) (t : unitInterval) :
    (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ 0 := by
  have h0 := t.property.1
  have h1 := sub_nonneg.mpr t.property.2
  rcases lt_or_gt_of_ne ha with h | h
  · have h' := lt_of_le_of_ne (not_lt.mp (mt hs.mpr h.not_gt)) hb
    exact ne_of_lt (show _ ∈ Set.Iio (0 : ℝ) from
      convex_Iio _ h h' h1 h0 (sub_add_cancel _ _))
  · exact ne_of_gt (show _ ∈ Set.Ioi (0 : ℝ) from
      convex_Ioi _ h (hs.mp h) h1 h0 (sub_add_cancel _ _))

/-- The destination vector is outside the span of the *entire* current frame. -/
private lemma raw_replace_path (h2 : 2 ≤ m) (hm : m < n) {s : Fin m → Bool}
    {P : Raw 𝕜 n m} (hp : P ∈ rawWordFiber 𝕜 n s) (i : Fin m)
    {w : Fin n → 𝕜} (hw : w ∉ Submodule.span 𝕜 (Set.range fun j => (P j).2))
    {b : ℝ} (hb : b ≠ 0) (hs : 0 < (P i).1 ↔ 0 < b) :
    JoinedIn (rawWordFiber 𝕜 n s) P (Function.update P i (b,w)) := by
  obtain ⟨hv,ha⟩ := (raw_thin_robust_iff hm P).mp hp.1
  let line := fun t : unitInterval => (1 - (t : ℝ)) • P i + (t : ℝ) • (b,w)
  let f := fun t => Function.update P i (line t)
  have hl : Continuous line := ((continuous_const.sub continuous_subtypeVal).smul
    continuous_const).add (continuous_subtypeVal.smul continuous_const)
  have hc : Continuous f := (continuous_update i).comp (continuous_const.prodMk hl)
  have h0 : f 0 = P := by simp [f,line]
  have h1 : f 1 = Function.update P i (b,w) := by simp [f,line]
  have hr (t) : f t ∈ robustLocus rawMap := by
    rw [raw_thin_robust_iff hm]
    constructor
    · have he : (fun j => (f t j).2) = Function.update (fun j => (P j).2) i
          ((1 - (t : ℝ)) • (P i).2 + (t : ℝ) • w) := by
        funext j
        by_cases h : j = i
        · subst j; rw [Function.update_self]; simp [f,line]
        · simp [f,Function.update_of_ne h]
      rw [he]
      exact raw_segment hv i hw _
    · intro j
      by_cases h : j = i
      · subst j; simp only [f,Function.update_self]; exact raw_segment_weight (ha i) hb hs t
      · simp only [f,Function.update_of_ne h]; exact ha j
  refine ⟨⟨⟨f,hc⟩,h0,h1⟩,fun t => ⟨hr t,?_⟩⟩
  have hsub : Set.range f ⊆ robustLocus rawMap := by
    rintro _ ⟨u,rfl⟩; exact hr u
  exact (raw_word_constant h2 hm (isPreconnected_range hc) hsub
    (Set.mem_range_self t) ⟨0,h0⟩).trans hp.2

theorem rawWordFiber_pathConnected (h2 : 2 ≤ m) (hm : m < n) (s : Fin m → Bool) :
    IsPathConnected (rawWordFiber 𝕜 n s) := by
  have aux (D : Finset (Fin m)) :
      ∀ P ∈ rawWordFiber 𝕜 n s, ∀ Q ∈ rawWordFiber 𝕜 n s,
        (∀ i, i ∉ D → P i = Q i) → JoinedIn (rawWordFiber 𝕜 n s) P Q := by
    induction D using Finset.induction_on with
    | empty =>
      intro P hp Q _ he
      rw [show Q = P from funext fun i => (he i (by simp)).symm]
      exact JoinedIn.refl hp
    | @insert i D _ ih =>
      intro P hp Q hq he
      obtain ⟨hv,-⟩ := (raw_thin_robust_iff hm P).mp hp.1
      obtain ⟨hu,hb⟩ := (raw_thin_robust_iff hm Q).mp hq.1
      obtain ⟨_,hw⟩ := raw_extra_direction hm hv
      obtain ⟨_,hz⟩ := raw_extra_direction hm hu
      obtain ⟨w,hwp,hwq⟩ := common_outside hw hz
      have hs : 0 < (P i).1 ↔ 0 < (Q i).1 := by
        have h := congrFun (hp.2.trans hq.2.symm) i
        simpa only [word,atomSignBool,collapse,decide_eq_decide,
          raw_trace_pos_iff _ (hv.ne_zero i),raw_trace_pos_iff _ (hu.ne_zero i)] using h
      have p := raw_replace_path h2 hm hp i hwp (hb i) hs
      have q := raw_replace_path h2 hm hq i hwq (hb i) Iff.rfl
      refine p.trans ((ih _ p.mem.2 _ q.mem.2 ?_).trans q.symm)
      intro j hj
      by_cases h : j = i
      · subst j; simp
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact he j (by simp [h,hj])
  obtain ⟨P,hp⟩ := rawWordFiber_nonempty (𝕜 := 𝕜) h2 hm s
  exact ⟨P,hp,fun Q hq => aux Finset.univ P hp Q hq fun i hi => (hi (Finset.mem_univ i)).elim⟩

theorem raw_thin_component_eq_wordFiber (h2 : 2 ≤ m) (hm : m < n)
    (c : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m)))) :
    ∃ s : Fin m → Bool, componentSet rawMap c = rawWordFiber 𝕜 n s := by
  obtain ⟨P,hP⟩ := componentSet_nonempty _ c
  have hp := componentSet_subset_robustLocus _ c hP
  let s := word (collapse P)
  refine ⟨s,Set.Subset.antisymm (fun Q hQ => ⟨componentSet_subset_robustLocus _ c hQ,
    raw_word_constant h2 hm (isConnected_componentSet _ c).isPreconnected
      (componentSet_subset_robustLocus _ c) hQ hP⟩) ?_⟩
  obtain ⟨d,hd⟩ := connected_subset_robustLocus_subset_component rawMap
    (rawWordFiber_pathConnected (𝕜 := 𝕜) h2 hm s).isConnected (fun _ h => h.1)
  have he : d = c := (hd (show P ∈ rawWordFiber 𝕜 n s from ⟨hp,rfl⟩)).choose_spec.symm.trans
    hP.choose_spec
  rwa [he] at hd

/-- The full list of ordered sign components, with exact and closed images. -/
theorem raw_thin_component_classification (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    ∃ e : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m))) ≃
        (Fin m → Bool),
      ∀ c, componentSet rawMap c = rawWordFiber 𝕜 n (e c) ∧
        rawMap '' componentSet rawMap c = stratum 𝕜 n m (weight (e c)) ∧
        rawOutputs 𝕜 n m c = sigLocus 𝕜 n m (weight (e c)) := by
  choose f hf using raw_thin_component_eq_wordFiber (𝕜 := 𝕜) h2 hm
  have hi : Function.Injective f := by
    intro a b he
    obtain ⟨P,hp⟩ := componentSet_nonempty _ a
    have hq : P ∈ componentSet rawMap b := by rwa [hf b, ← he, ← hf a]
    exact hp.choose_spec.symm.trans hq.choose_spec
  have hs : Function.Surjective f := by
    intro s
    obtain ⟨P,hp⟩ := rawWordFiber_nonempty (𝕜 := 𝕜) h2 hm s
    let c := ConnectedComponents.mk (⟨P,hp.1⟩ : robustLocus rawMap)
    have h : P ∈ componentSet rawMap c := ⟨hp.1,rfl⟩
    rw [hf c] at h
    exact ⟨c,h.2.symm.trans hp.2⟩
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun c => ⟨hf c,?_⟩⟩
  have he : rawMap '' componentSet rawMap c = stratum 𝕜 n m (weight (f c)) := by
    change (effMap 𝕜 n m ∘ collapse) '' _ = _
    rw [Set.image_comp, hf c, rawWordFiber_image h2 hm, wordFiber_image h2 hm.le]
  exact ⟨he,by rw [rawOutputs,he,closure_stratum (weight_le _) hm.le]; rfl⟩

theorem raw_thin_component_count (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Nat.card (ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m)))) =
      2 ^ m := by
  obtain ⟨e,-⟩ := raw_thin_component_classification 𝕜 h2 hm
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

/-- Collapse induces a one-to-one correspondence on components. For each
component the exact output equals that of its partner. -/
theorem raw_thin_components (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    ∃ e : ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m))) ≃
        ConnectedComponents (robustLocus (effMap 𝕜 n m)),
      ∀ c, componentSet rawMap c = collapse ⁻¹' componentSet (effMap 𝕜 n m) (e c) ∧
        collapse '' componentSet rawMap c = componentSet (effMap 𝕜 n m) (e c) ∧
        rawMap '' componentSet rawMap c = effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) (e c) ∧
        rawOutputs 𝕜 n m c = outputs 𝕜 n m (e c) := by
  obtain ⟨r,hr⟩ := raw_thin_component_classification 𝕜 h2 hm
  obtain ⟨s,hs⟩ := component_classification 𝕜 h2 hm.le
  let e := r.trans s.symm
  refine ⟨e,fun c => ?_⟩
  have hc : componentSet rawMap c = collapse ⁻¹' componentSet (effMap 𝕜 n m) (e c) := by
    rw [(hr c).1, (hs (e c)).1, rawWordFiber_eq_preimage h2 hm]
    simp [e]
  have hi : collapse '' componentSet rawMap c = componentSet (effMap 𝕜 n m) (e c) := by
    rw [hc, Set.image_preimage_eq _ collapse_surjective]
  have hy : rawMap '' componentSet rawMap c = effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) (e c) := by
    change (effMap 𝕜 n m ∘ collapse) '' _ = _
    rw [Set.image_comp,hi]
  exact ⟨hc,hi,hy,congrArg closure hy⟩

theorem raw_thin_outputs_eq (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Set.range (rawOutputs 𝕜 n m) = Set.range (outputs 𝕜 n m) := by
  obtain ⟨e,he⟩ := raw_thin_components 𝕜 h2 hm
  rw [show rawOutputs 𝕜 n m = outputs 𝕜 n m ∘ e from funext fun c => (he c).2.2.2,
    e.surjective.range_comp]

theorem raw_thin_outputs_eq_signatures (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    Set.range (rawOutputs 𝕜 n m) = Set.range (sigFamily 𝕜 n m) := by
  obtain ⟨f,hf,he⟩ := output_signature 𝕜 h2 hm.le
  rw [raw_thin_outputs_eq 𝕜 h2 hm, show outputs 𝕜 n m = sigFamily 𝕜 n m ∘ f from funext he,
    hf.range_comp]

theorem raw_thin_errors (h2 : 2 ≤ m) (hm : m < n) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (rawOutputs 𝕜 n m) = WithNorm.W_inf_norm N (outputs 𝕜 n m) ∧
      ∀ j, WithNorm.W_norm N (rawOutputs 𝕜 n m) j = WithNorm.W_norm N (outputs 𝕜 n m) j :=
  errors_of_range_eq N (raw_thin_outputs_eq 𝕜 h2 hm)

theorem raw_thin_schatten (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n)
    (t : ℝ) (ht : 1 ≤ t) :
    WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (rawOutputs 𝕜 n m) ^ t =
      1 - (m : ℝ) / (n : ℝ) ∧
    WithNorm.W_norm (schattenNorm 𝕜 n t ht) (rawOutputs 𝕜 n m) 1 ^ t =
      1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ) := by
  obtain ⟨hi,h⟩ := raw_thin_errors h2 hm (schattenNorm 𝕜 n t ht)
  rw [hi,h 1]
  exact component_schatten 𝕜 h2 hm.le t ht

theorem raw_thin_opNorm (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    WithNorm.W_inf_norm (opNormHerm 𝕜 n) (rawOutputs 𝕜 n m) = 1 ∧
    WithNorm.W_norm (opNormHerm 𝕜 n) (rawOutputs 𝕜 n m) 1 = 1 := by
  obtain ⟨hi,h⟩ := raw_thin_errors h2 hm (opNormHerm 𝕜 n)
  rw [hi,h 1]
  exact component_opNorm 𝕜 h2 hm

/-- The 2^m ordered components have exactly m+1 distinct closed images. -/
theorem raw_thin_distinct_outputs (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    (Set.range (rawOutputs 𝕜 n m)).ncard = m + 1 := by
  have hi : Function.Injective (sigFamily 𝕜 n m) := by
    intro p q he
    obtain ⟨Y,_,hy⟩ := private_signature (𝕜 := 𝕜) p hm.le
    exact ((hy q).mp (by rw [← he]; exact (hy p).mpr rfl)).symm
  rw [raw_thin_outputs_eq_signatures 𝕜 h2 hm, Set.ncard_range_of_injective hi,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Groups confined to component closures need at least m+1 labels for
dense coverage, including for an infinite set of labels. -/
theorem raw_thin_dense_lower_bound (h2 : 2 ≤ m) (hm : m < n) {ι : Type*}
    (S : ι → Set (Raw 𝕜 n m)) (hc : ∀ i, ∃ c, S i ⊆ closure (componentSet rawMap c))
    (hd : closure (⋃ i, rawMap '' S i) = closure (Set.range (rawMap (𝕜 := 𝕜) (n := n) (m := m)))) :
    Nonempty (Fin (m+1) ↪ ι) := by
  obtain ⟨e,he⟩ := raw_thin_components 𝕜 h2 hm
  apply dense_refinement_lower_bound h2 hm.le (fun i => collapse '' S i)
  · intro i
    obtain ⟨c,hc⟩ := hc i
    refine ⟨e c,?_⟩
    rw [← (he c).2.1]
    exact (Set.image_mono hc).trans (image_closure_subset_closure_image continuous_collapse)
  · rw [closure_raw_range] at hd
    rw [closure_range_effMap,← hd]
    exact congrArg closure (Set.iUnion_congr fun i => (Set.image_comp (effMap 𝕜 n m)
      collapse (S i)).symm)

theorem raw_thin_dense_upper_bound (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    ∃ g : Fin (m+1) → ConnectedComponents (robustLocus (rawMap (𝕜 := 𝕜) (n := n) (m := m))),
      closure (⋃ p, rawMap '' componentSet rawMap (g p)) =
        closure (Set.range (rawMap (𝕜 := 𝕜) (n := n) (m := m))) := by
  obtain ⟨e,he⟩ := raw_thin_components 𝕜 h2 hm
  obtain ⟨g,hg⟩ := dense_component_upper_bound 𝕜 h2 hm.le
  refine ⟨e.symm ∘ g,?_⟩
  rw [closure_range_effMap] at hg
  rw [closure_raw_range,← hg]
  exact congrArg closure (Set.iUnion_congr fun p => by
    rw [(he _).2.2.1,Function.comp_apply,Equiv.apply_symm_apply])

theorem raw_thin_schatten_gap (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n)
    (t : ℝ) (ht : 1 ≤ t) :
    WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (rawOutputs 𝕜 n m) <
      WithNorm.W_norm (schattenNorm 𝕜 n t ht) (rawOutputs 𝕜 n m) 1 := by
  obtain ⟨hi,hf⟩ := raw_thin_schatten 𝕜 h2 hm t ht
  have hp : 0 ≤ WithNorm.W_norm (schattenNorm 𝕜 n t ht) (rawOutputs 𝕜 n m) 1 := by
    apply Real.sInf_nonneg
    rintro _ ⟨T,hT,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact menuPointErr_nonneg _ _ _ _
  by_contra! h
  have hl := Real.rpow_le_rpow hp h (by linarith : 0 ≤ t)
  rw [hf,hi] at hl
  have hnm : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhalf : ((m / 2 : ℕ) : ℝ) < m := by exact_mod_cast (show m / 2 < m by omega)
  exact (not_le_of_gt (sub_lt_sub_left ((div_lt_div_iff_of_pos_right hnm).mpr hhalf) 1)) hl

end StructureCompetition.RankOneAtom

module

public import StructureCompetition.Symmetric.SignWords
public import StructureCompetition.Symmetric.RawAndQuotient

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}



/-- Choose a common replacement outside two proper spans. -/
lemma common_outside {S T : Submodule 𝕜 (Fin n → 𝕜)} {u v : Fin n → 𝕜}
    (hu : u ∉ S) (hv : v ∉ T) : ∃ w, w ∉ S ∧ w ∉ T := by
  by_cases hut : u ∈ T
  · by_cases hvs : v ∈ S
    · exact ⟨u+v, fun h => hu ((S.add_mem_iff_left hvs).mp h),
        fun h => hv ((T.add_mem_iff_right hut).mp h)⟩
    · exact ⟨v,hvs,hv⟩
  · exact ⟨u,hu,hut⟩

/-- At least one choice of the sign of the destination avoids the forbidden
span for the entire real segment. This works for both scalar fields. -/
lemma choose_segment {S : Submodule 𝕜 (Fin n → 𝕜)} {v w : Fin n → 𝕜}
    (hv : v ∉ S) (hw : w ∉ S) :
    ∃ z, (z = w ∨ z = -w) ∧ ∀ t : unitInterval,
      (1 - (t : ℝ)) • v + (t : ℝ) • z ∉ S := by
  by_cases h : ∀ t : unitInterval, (1 - (t : ℝ)) • v + (t : ℝ) • w ∉ S
  · exact ⟨w, Or.inl rfl, h⟩
  push Not at h
  obtain ⟨⟨t, ht0, ht1⟩, ht⟩ := h
  change (1 - t) • v + t • w ∈ S at ht
  have ht : 0 < t ∧ t < 1 ∧ (1 - t) • v + t • w ∈ S := by
    refine ⟨lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_,ht⟩
    · rintro rfl; simp [hv] at ht
    · rintro rfl; simp [hw] at ht
  refine ⟨-w, Or.inr rfl, ?_⟩
  rintro ⟨s, hs0, hs1⟩ hs
  change (1 - s) • v + s • (-w) ∈ S at hs
  have hsum := S.add_mem (S.smul_of_tower_mem s ht.2.2) (S.smul_of_tower_mem t hs)
  rw [smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_comm t s, add_add_add_comm, add_neg_cancel, add_zero, ← add_smul] at hsum
  have hpos : 0 < s * (1-t) + t * (1-s) := by
    rcases hs0.eq_or_lt with h | h
    · subst s; simpa using ht.1
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr ht.2.1))
        (mul_nonneg ht.1.le (sub_nonneg.mpr hs1))
  exact hv ((S.smul_mem_iff hpos.ne').mp hsum)

lemma replace_independent {V : Fin m → Fin n → 𝕜} (hv : LinearIndependent 𝕜 V)
    (i : Fin m) {w : Fin n → 𝕜}
    (hw : w ∉ Submodule.span 𝕜 (V '' (Set.univ \ {i}))) :
    LinearIndependent 𝕜 (Function.update V i w) := by
  have he : Set.EqOn V (Function.update V i w) (Set.univ \ {i}) :=
    fun _ hj => (Function.update_of_ne hj.2 _ _).symm
  have hh := (hv.linearIndepOn _).congr he
  rw [he.image_eq] at hw
  have h : (Function.update V i w) i ∉ Submodule.span 𝕜 (Function.update V i w '' (Set.univ \ {i})) := by
    rwa [Function.update_self]
  simpa only [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_univ i),
    linearIndepOn_univ_iff] using hh.insert h

private noncomputable def otherSpan (A : Fin m → RankOneAtom 𝕜 n) (i : Fin m) :=
  Submodule.span 𝕜 ((fun j => atomDir (A j)) '' (Set.univ \ {i}))

private lemma replace_robust (h2 : 2 ≤ m) (hm : m ≤ n)
    {A : Fin m → RankOneAtom 𝕜 n} (ha : A ∈ robustLocus (effMap 𝕜 n m))
    (i : Fin m) {w : Fin n → 𝕜} (hw : w ∉ otherSpan A i) :
    Function.update A i (mkAtom (atomSignReal (A i)) w) ∈ robustLocus (effMap 𝕜 n m) := by
  let V := Function.update (fun j => atomDir (A j)) i w
  let P : Raw 𝕜 n m := fun j => (atomSignReal (A j), V j)
  have he : Function.update A i (mkAtom (atomSignReal (A i)) w) = collapse P := by
    funext j
    by_cases hj : j = i
    · subst j; simp [collapse, P, V]
    · simp [collapse, P, V, Function.update_of_ne hj, mkAtom_dir]
  rw [he, robust_iff_full_rank h2 hm]
  apply (raw_full_rank_iff P).mpr
  exact ⟨replace_independent ((robust_iff_independent h2 hm A).mp ha) i hw,
    fun j => by simp [P, atomSignReal]; split <;> norm_num⟩

private lemma replace_path (h2 : 2 ≤ m) (hm : m ≤ n) {s : Fin m → Bool}
    {A : Fin m → RankOneAtom 𝕜 n} (ha : A ∈ wordFiber 𝕜 n s)
    (i : Fin m) {w : Fin n → 𝕜} (hw : w ∉ otherSpan A i) :
    JoinedIn (wordFiber 𝕜 n s) A (Function.update A i (mkAtom (atomSignReal (A i)) w)) := by
  let v := atomDir (A i)
  have hv : v ∉ otherSpan A i :=
    linearIndependent_iff_notMem_span.mp ((robust_iff_independent h2 hm A).mp ha.1) i
  obtain ⟨z,hz,havoid⟩ := choose_segment hv hw
  let line := fun t : unitInterval => (1 - (t : ℝ)) • v + (t : ℝ) • z
  let f := fun t => Function.update A i (mkAtom (atomSignReal (A i)) (line t))
  have hl : Continuous line := ((continuous_const.sub continuous_subtypeVal).smul
    continuous_const).add (continuous_subtypeVal.smul continuous_const)
  have hc : Continuous f := (continuous_update i).comp (continuous_const.prodMk
    (continuous_mkAtom.comp (continuous_const.prodMk hl)))
  have h0 : f 0 = A := by simp [f, line, v, mkAtom_dir]
  have h1 : f 1 = Function.update A i (mkAtom (atomSignReal (A i)) w) := by
    have he : rankOne z = rankOne w := by
      rcases hz with rfl|rfl
      · rfl
      · ext a b; simp [rankOne_apply]
    have hmk : mkAtom (atomSignReal (A i)) z = mkAtom (atomSignReal (A i)) w :=
      Subtype.ext (by rw [mkAtom_coe, mkAtom_coe, he])
    simp [f, line, hmk]
  have hr : ∀ t, f t ∈ robustLocus (effMap 𝕜 n m) :=
    fun t => replace_robust h2 hm ha.1 i (havoid t)
  refine ⟨⟨⟨f,hc⟩,h0,h1⟩, fun t => ⟨hr t, ?_⟩⟩
  have hs : Set.range f ⊆ robustLocus (effMap 𝕜 n m) := by
    rintro _ ⟨u,rfl⟩; exact hr u
  exact (word_constant h2 hm (isPreconnected_range hc) hs (Set.mem_range_self t)
    ⟨0,h0⟩).trans ha.2

/-- Synchronize one column at a time. The two paths may independently
negate their common destination because the atom forgets that choice. -/
theorem wordFiber_pathConnected (h2 : 2 ≤ m) (hm : m ≤ n) (s : Fin m → Bool) :
    IsPathConnected (wordFiber 𝕜 n s) := by
  have aux (D : Finset (Fin m)) :
      ∀ A ∈ wordFiber 𝕜 n s, ∀ B ∈ wordFiber 𝕜 n s,
        (∀ i, i ∉ D → A i = B i) → JoinedIn (wordFiber 𝕜 n s) A B := by
    induction D using Finset.induction_on with
    | empty =>
      intro A ha B _ he
      rw [show B = A from funext fun i => (he i (by simp)).symm]
      exact JoinedIn.refl ha
    | @insert i D _ ih =>
      intro A ha B hb he
      have hva : atomDir (A i) ∉ otherSpan A i :=
        linearIndependent_iff_notMem_span.mp ((robust_iff_independent h2 hm A).mp ha.1) i
      have hvb : atomDir (B i) ∉ otherSpan B i :=
        linearIndependent_iff_notMem_span.mp ((robust_iff_independent h2 hm B).mp hb.1) i
      obtain ⟨w,hwa,hwb⟩ := common_outside hva hvb
      have pa := replace_path h2 hm ha i hwa
      have pb := replace_path h2 hm hb i hwb
      refine pa.trans ((ih _ pa.mem.2 _ pb.mem.2 ?_).trans pb.symm)
      intro j hj
      by_cases h : j = i
      · subst j
        have hw := congrFun (ha.2.trans hb.2.symm) i
        simp only [word, atomSignBool, decide_eq_decide] at hw
        simp only [Function.update_self, atomSignReal, hw]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact he j (by simp [h,hj])
  obtain ⟨A,ha⟩ := wordFiber_nonempty (𝕜 := 𝕜) h2 hm s
  exact ⟨A,ha,fun B hb => aux Finset.univ A ha B hb fun i hi => (hi (Finset.mem_univ i)).elim⟩

theorem component_eq_wordFiber (h2 : 2 ≤ m) (hm : m ≤ n)
    (c : ConnectedComponents (robustLocus (effMap 𝕜 n m))) :
    ∃ s : Fin m → Bool, componentSet (effMap 𝕜 n m) c = wordFiber 𝕜 n s := by
  obtain ⟨A, hA⟩ := componentSet_nonempty _ c
  have hr := componentSet_subset_robustLocus _ c hA
  refine ⟨word A, Set.Subset.antisymm (fun B hb => ⟨componentSet_subset_robustLocus _ c hb,
    word_constant h2 hm (isConnected_componentSet _ c).isPreconnected
      (componentSet_subset_robustLocus _ c) hb hA⟩) ?_⟩
  have hs := (wordFiber_pathConnected (𝕜 := 𝕜) h2 hm (word A)).isConnected.isPreconnected
    |>.subset_connectedComponentIn (show A ∈ wordFiber 𝕜 n (word A) from ⟨hr,rfl⟩)
      (F := robustLocus (effMap 𝕜 n m)) (fun _ h => h.1)
  rw [connectedComponentIn_eq_image hr] at hs
  intro B hb
  obtain ⟨⟨B,hB⟩,hc,rfl⟩ := hs hb
  exact ⟨hB, (ConnectedComponents.coe_eq_coe'.mpr hc).trans hA.choose_spec⟩

/-- Complete component classification before permuting the slots. -/
theorem component_classification (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n) :
    ∃ e : ConnectedComponents (robustLocus (effMap 𝕜 n m)) ≃ (Fin m → Bool),
      ∀ c, componentSet (effMap 𝕜 n m) c = wordFiber 𝕜 n (e c) ∧
        closure (effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) c) =
          sigLocus 𝕜 n m (weight (e c)) := by
  choose f hf using component_eq_wordFiber (𝕜 := 𝕜) h2 hm
  have hi : Function.Injective f := by
    intro a b he
    obtain ⟨A,ha⟩ := componentSet_nonempty _ a
    have hb : A ∈ componentSet (effMap 𝕜 n m) b := by rwa [hf b, ← he, ← hf a]
    obtain ⟨h,he⟩ := ha
    exact he.symm.trans hb.choose_spec
  have hs : Function.Surjective f := by
    intro s
    obtain ⟨A,ha⟩ := wordFiber_nonempty (𝕜 := 𝕜) h2 hm s
    let c := ConnectedComponents.mk (⟨A,ha.1⟩ : robustLocus (effMap 𝕜 n m))
    have h : A ∈ componentSet (effMap 𝕜 n m) c := ⟨ha.1,rfl⟩
    rw [hf c] at h
    exact ⟨c, h.2.symm.trans ha.2⟩
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩, fun c => ⟨hf c, ?_⟩⟩
  rw [hf c]
  exact wordFiber_closure h2 hm _

theorem component_count (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n) :
    Nat.card (ConnectedComponents (robustLocus (effMap 𝕜 n m))) = 2 ^ m := by
  obtain ⟨e,-⟩ := component_classification 𝕜 h2 hm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

end StructureCompetition.RankOneAtom

module

public import RankCompetition.NR01.OddSlice

/-!
# Vertices of slices

The local step argument applies to any subset of the inequalities. Hence it
also applies in a neighborhood of an old nonsimple vertex, where inequalities
that were strict at that vertex can be omitted temporarily.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)}
  {x y b c u : I → ℝ} {R S : Finset I}

abbrev Points (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) :=
  {x : I → ℝ // Vertex W b x}

theorem active_injective (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) :
    Function.Injective (fun x : Points W b => active x.val) := by
  intro x y e
  change active x.val = active y.val at e
  exact Subtype.ext (x.property.unique y.property.1.1 (by rw [e]))

noncomputable instance pointsFintype (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) :
    Fintype (Points W b) := Fintype.ofInjective _ (active_injective W b)

omit [Fintype I] in
theorem step (hx : ∀ i ∈ R, 0 ≤ x i) (hdir : ∀ i ∈ R, x i = 0 → 0 ≤ u i)
    (hneg : ∃ i ∈ R, u i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i ∈ R, 0 ≤ (x + t • u) i) ∧
      ∃ j ∈ R, 0 < x j ∧ u j < 0 ∧ (x + t • u) j = 0 := by
  obtain ⟨i, hi, hui⟩ := hneg
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (R.filter fun k => u k < 0)
    (fun k => x k / (-u k)) ⟨i, Finset.mem_filter.mpr ⟨hi, hui⟩⟩
  obtain ⟨hjR, hjneg⟩ := Finset.mem_filter.mp hj
  have hxj : 0 < x j := (hx j hjR).lt_of_ne fun e =>
    hjneg.not_ge (hdir j hjR e.symm)
  let t := x j / (-u j)
  have ht : 0 < t := div_pos hxj (neg_pos.mpr hjneg)
  refine ⟨t, ht, ?_, j, hjR, hxj, hjneg, ?_⟩
  · intro k hk
    change 0 ≤ x k + t * u k
    by_cases h : u k < 0
    · have he : t ≤ x k / (-u k) := hmin k (Finset.mem_filter.mpr ⟨hk, h⟩)
      have hle := (le_div_iff₀ (neg_pos.mpr h)).mp he
      linarith
    · exact add_nonneg (hx k hk) (mul_nonneg ht.le (not_lt.mp h))
  · change x j + t * u j = 0
    have he : t * (-u j) = x j := div_mul_cancel₀ _ (neg_pos.mpr hjneg).ne'
    linarith

theorem face_point (hR : Determines W R) (hS : S ⊆ R)
    (hy : y - b ∈ W) (hyR : ∀ i ∈ R, 0 ≤ y i) (hyS : S ⊆ active y) :
    ∃ z : I → ℝ, z - b ∈ W ∧ (∀ i ∈ R, 0 ≤ z i) ∧ S ⊆ active z ∧
      ∃ A : Finset I, A ⊆ R ∧ A ⊆ active z ∧ Determines W A := by
  classical
  let options := Finset.univ.filter fun A : Finset I =>
    ∃ z : I → ℝ, z - b ∈ W ∧ (∀ i ∈ R, 0 ≤ z i) ∧ S ⊆ active z ∧ A = R ∩ active z
  have ho : options.Nonempty :=
    ⟨R ∩ active y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hyR, hyS, rfl⟩⟩
  obtain ⟨A, hA, hmax⟩ := options.exists_max_image Finset.card ho
  obtain ⟨z, hz, hzR, hzS, rfl⟩ := (Finset.mem_filter.mp hA).2
  refine ⟨z, hz, hzR, hzS, R ∩ active z, Finset.inter_subset_left,
    Finset.inter_subset_right, ?_⟩
  intro v hv hvzero
  by_contra hvne
  have exists_neg : ∃ u ∈ W, (∀ i ∈ R ∩ active z, u i = 0) ∧ ∃ i ∈ R, u i < 0 := by
    have hem : ∃ i ∈ R, v i ≠ 0 := by
      by_contra! hn
      exact hvne (hR v hv hn)
    obtain ⟨i, hi, hne⟩ := hem
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨v, hv, hvzero, i, hi, h⟩
    · refine ⟨-v, W.neg_mem hv, ?_, i, hi, neg_neg_of_pos h⟩
      intro j hj
      simp [hvzero j hj]
  obtain ⟨u, hu, hu0, hun⟩ := exists_neg
  obtain ⟨t, _, hw, j, hj, hjz, _, hjw⟩ := step hzR
    (fun i hi e => le_of_eq (hu0 i (Finset.mem_inter.mpr ⟨hi, mem_active.mpr e⟩)).symm) hun
  have hnew : z + t • u - b ∈ W := by
    rw [add_sub_right_comm]
    exact W.add_mem hz (W.smul_mem _ hu)
  have hp : R ∩ active z ⊆ active (z + t • u) := by
    intro i hi
    simp [hu0 i hi, mem_active.mp (Finset.mem_inter.mp hi).2]
  have hs' : S ⊆ active (z + t • u) := (Finset.subset_inter hS hzS).trans hp
  have hss : R ∩ active z ⊂ R ∩ active (z + t • u) := by
    refine (Finset.ssubset_iff_of_subset
      (Finset.subset_inter Finset.inter_subset_left hp)).mpr ?_
    exact ⟨j, Finset.mem_inter.mpr ⟨hj, mem_active.mpr hjw⟩, fun e =>
      hjz.ne' (mem_active.mp (Finset.mem_inter.mp e).2)⟩
  exact (Finset.card_lt_card hss).not_ge
    (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hnew, hw, hs', rfl⟩))

theorem vertex_above (hx : Feasible W b x) :
    ∃ v : Points W b, active x ⊆ active v.val := by
  have hd : Determines W Finset.univ := fun z _ h => funext fun i => h i (Finset.mem_univ i)
  obtain ⟨z, hz, hp, hs, A, _, ha, hdet⟩ :=
    face_point hd (Finset.subset_univ (active x)) hx.1
      (fun i _ => hx.2 i) (Finset.Subset.refl _)
  exact ⟨⟨z, ⟨hz, fun i => hp i (Finset.mem_univ i)⟩,
    fun u hu h => hdet u hu (fun i hi => h i (ha hi))⟩, hs⟩

theorem Preserves.specialize (h : Preserves W b c) (hc : Generic W c)
    (hy : Vertex W c y) :
    ∃ x : Points W b, active y ⊆ active x.val := by
  let hA := hc.basis hy
  obtain ⟨hx, hs⟩ := solve_spec hA b
  refine ⟨⟨solve hA b, ⟨hx, ?_⟩, ?_⟩, hs⟩
  · intro i
    by_contra! hn
    have hlt := (h _ hA i).2 hn
    rw [solve_eq hA hy.1.1 (Finset.Subset.refl _)] at hlt
    exact hlt.not_ge (hy.1.2 i)
  · exact fun z hz he => hy.2 z hz fun i hi => he i (hs hi)

/-- A feasible set of new labels already active at x can be realized in
the group of perturbed vertices specializing to x. -/
theorem Preserves.local_lift (h : Preserves W b c) (hc : Generic W c)
    (hx : Vertex W b x) (hy : Feasible W c y)
    (hS : S ⊆ active x) (hS' : S ⊆ active y) :
    ∃ z : Points W c, S ⊆ active z.val ∧ active z.val ⊆ active x := by
  obtain ⟨z, hz, hzR, hzS, A, hA, ha, hd⟩ :=
    face_point hx.2 hS hy.1 (fun i _ => hy.2 i) hS'
  have hb : BasisSet W A := ⟨hd.inj, hc.surj hz ha⟩
  have pos (i : I) (hi : i ∉ active x) : 0 < z i := by
    have hp : 0 < x i := (hx.1.2 i).lt_of_ne fun e => hi (mem_active.mpr e.symm)
    have he := (h _ hb i).1
    rw [solve_eq hb hx.1.1 hA, solve_eq hb hz ha] at he
    exact he hp
  have hn : ∀ i, 0 ≤ z i := fun i => by
    by_cases hi : i ∈ active x
    · exact hzR i hi
    · exact (pos i hi).le
  refine ⟨⟨z, ⟨hz, hn⟩, fun u hu he => hd u hu fun i hi => he i (ha hi)⟩, hzS, ?_⟩
  intro i hi
  by_contra h'
  exact (pos i h').ne' (mem_active.mp hi)

theorem Preserves.embedding (h : Preserves W b c) (hc : Generic W c) (hp : ∀ i, 0 < c i) :
    ∃ f : Points W b ↪ Points W c, ∀ x, active (f x).val ⊆ active x.val := by
  have hfeas : Feasible W c c := ⟨by simp, fun i => (hp i).le⟩
  have hex (x : Points W b) : ∃ z : Points W c, active z.val ⊆ active x.val := by
    obtain ⟨z, _, hz⟩ := h.local_lift hc x.property hfeas
      (Finset.empty_subset _) (Finset.empty_subset _)
    exact ⟨z, hz⟩
  choose f hf using hex
  refine ⟨⟨f, ?_⟩, hf⟩
  intro x y e
  have hfx := hf x
  rw [e] at hfx
  exact Subtype.ext ((f y).property.2.unique x.property.1.1 y.property.1.1
    fun _ hi => (mem_active.mp (hfx hi)).trans (mem_active.mp (hf y hi)).symm)

end RankCompetition.NR01.Odd.Slice

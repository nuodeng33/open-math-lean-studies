module

public import RankCompetition.NR01.TransferGraphBound

/-! Allow one additional forbidden triple. Conditioning on the presence
or absence of one label of this triple restores the graph case. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] [Fintype I] {A : V → Finset I}
  {W : Finset V} {g : Conflicts I} {D : Finset I} {i j : I}

/-- The selected masks are maximal subject to the graph constraints
and the single forbidden triple D. -/
structure Almost (g : Conflicts I) (A : V → Finset I) (D : Finset I) : Prop where
  three : D.card = 3
  forbid : ∀ x, ¬D ⊆ A x
  free : ∀ x, ∀ i ∈ A x, ∀ j ∈ A x, j ∈ g.near i → i = j
  maximal : ∀ x i, (∃ j ∈ g.near i, j ∈ A x) ∨ (i ∈ D ∧ D.erase i ⊆ A x)

def augment (g : Conflicts I) (D : Finset I) (i : I) : Conflicts I where
  near j := if j ∈ D.erase i then g.near j ∪ D.erase i else g.near j
  refl j := by split <;> simp [g.refl]
  symm := by
    intro j k hk
    by_cases hu : k ∈ D.erase i
    · rw [ite_eq_left hu] at hk
      rcases mem_union.mp hk with h | h
      · split
        · exact mem_union_left _ (g.symm h)
        exact g.symm h
      rw [ite_eq_left h]
      exact mem_union_right _ hu
    rw [ite_eq_right hu] at hk
    split
    · exact mem_union_left _ (g.symm hk)
    exact g.symm hk

omit [Fintype I] in
lemma Almost.aug_free (h : g.Almost A D) (hi : i ∈ D) {x : V}
    (hx : i ∈ A x) (j : I) (hj : j ∈ A x) (k : I) (hk : k ∈ A x)
    (he : k ∈ (g.augment D i).near j) : j = k := by
  simp only [augment] at he
  split at he
  next h₁ =>
    rcases mem_union.mp he with he | h₂
    · exact h.free x j hj k hk he
    by_contra hne
    apply h.forbid x
    have hsub : {i,j,k} ⊆ D := by
      exact insert_subset hi (insert_subset (mem_erase.mp h₁).2
        (singleton_subset_iff.mpr (mem_erase.mp h₂).2))
    have ht : D = {i,j,k} := by
      symm
      apply eq_of_subset_of_card_le hsub
      have hji := (mem_erase.mp h₁).1
      have hki := (mem_erase.mp h₂).1
      simp [h.three,hne,hji.symm,hki.symm]
    rw [ht]
    exact insert_subset hx (insert_subset hj (singleton_subset_iff.mpr hk))
  exact h.free x j hj k hk he

lemma Almost.present (h : g.Almost A D) (hi : i ∈ D) (hw : ∀ x ∈ W, i ∈ A x) :
    (g.augment D i).State A W (univ \ g.near i) := by
  constructor
  · intro x hx y hy j hj
    have he : j ∈ g.near i := by simpa using hj
    exact ⟨fun hv => (h.free x i (hw x hx) j hv he) ▸ hw y hy,
      fun hv => (h.free y i (hw y hy) j hv he) ▸ hw x hx⟩
  · exact fun x hx => h.aug_free hi (hw x hx)
  intro x hx k hk
  have hn := (mem_sdiff.mp hk).2
  have hki : k ≠ i := by rintro rfl; exact hn (g.refl _)
  have aux (l) (hl : l ≠ i) (hv : l ∈ A x) (he : l ∈ (g.augment D i).near k) :
      ∃ j ∈ (g.augment D i).neighbors (univ \ g.near i) k, j ∈ A x := by
    refine ⟨l, mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩,hv⟩
    exact fun hu => hl (h.free x i (hw x hx) l hv hu).symm
  rcases h.maximal x k with ⟨l,hl,hv⟩|⟨hkD,he⟩
  · apply aux l _ hv
    · simp only [augment]
      split <;> simp [hl]
    intro e
    subst l
    exact hn (g.symm hl)
  have hcard : (D.erase k).card = 2 := by
    have hc := card_erase_add_one hkD
    have ht := h.three
    omega
  obtain ⟨l,hli⟩ := Finset.exists_mem_ne (show 1 < (D.erase k).card by omega) i
  have hl := hli.1
  apply aux l hli.2 (he hl)
  simp [augment,hki,hkD,hli.2,(mem_erase.mp hl).2]

lemma Almost.absent (h : g.Almost A D) (hi : i ∈ D) (hw : ∀ x ∈ W, i ∉ A x) :
    g.State A W (univ.erase i) := by
  constructor
  · intro x hx y hy j hj
    have he : j = i := by simpa using hj
    simp [he,hw x hx,hw y hy]
  · exact fun x _ => h.free x
  intro x hx j hj
  rcases h.maximal x j with ⟨l,hl,hv⟩|⟨_,he⟩
  · refine ⟨l,mem_inter.mpr ⟨hl,mem_erase.mpr ⟨?_,mem_univ _⟩⟩,hv⟩
    exact fun e => hw x hx (e ▸ hv)
  exact (hw x hx (he (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩))).elim

omit [Fintype I] in
lemma State.force {s : Finset I} (h : g.State A W s) (i : I) (hw : ∀ x ∈ W, i ∈ A x) :
    g.State A W (s \ g.near i) := by
  have he : restrictVertices A W i = W := filter_true_of_mem hw
  simpa only [he] using h.cut i

omit [Fintype I] in
lemma State.drop {s : Finset I} (h : g.State A W s) (i : I) (hw : ∀ x ∈ W, i ∉ A x) :
    g.State A W (s.erase i) := by
  constructor
  · intro x hx y hy j hj
    by_cases he : j = i
    · simp [he,hw x hx,hw y hy]
    exact h.fixed x hx y hy j (fun hg => hj (mem_erase.mpr ⟨he,hg⟩))
  · exact h.free
  intro x hx j hj
  obtain ⟨k,hk,hxk⟩ := h.maximal _ hx j (mem_erase.mp hj).2
  have hn : k ≠ i := by rintro rfl; exact hw x hx hxk
  exact ⟨k,mem_inter.mpr ⟨(mem_inter.mp hk).1,mem_erase.mpr ⟨hn,(mem_inter.mp hk).2⟩⟩,hxk⟩

lemma State.bound_removed {s R : Finset I} (h : g.State A W s)
    (hr : Reversible A) (hR : Disjoint R s) :
    3*W.card ≤ budget (Fintype.card I - R.card) := by
  have hu := card_le_univ (R ∪ s)
  rw [card_union_of_disjoint hR] at hu
  exact (h.bound hr).trans (budget_mono (by omega))

end RankCompetition.NR01.Transfer.Conflicts

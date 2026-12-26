module

public import RankCompetition.NR01.OddShelling

/-!
# Counting active faces

Count each set of k labels in its unique objective interval and repeat with
the reversed objective. A second, independent incidence count bounds successive
levels of the resulting downward closed family.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

def faces (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (k : ℕ) : Finset (Finset I) :=
  (univ.powersetCard k).filter fun S => ∃ x : Points W b, S ⊆ active x.val

theorem mem_faces {S : Finset I} {k : ℕ} :
    S ∈ faces W b k ↔ S.card = k ∧ ∃ x : Points W b, S ⊆ active x.val := by
  simp [faces]

def num (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (k : ℕ) := (faces W b k).card

theorem num_le (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (k : ℕ) :
    num W b k ≤ (Fintype.card I).choose k := by
  simpa [num, faces] using
    (card_le_card (filter_subset (fun S => ∃ x : Points W b, S ⊆ active x.val)
      (univ.powersetCard k)))

theorem faces_full {k : ℕ} (h : num W b k = (Fintype.card I).choose k)
    {S : Finset I} (hs : S.card = k) :
    ∃ x : Points W b, S ⊆ active x.val := by
  have he : faces W b k = univ.powersetCard k := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_powersetCard, card_univ, ← h]
    exact le_rfl
  have hm : S ∈ faces W b k := he.symm ▸ mem_powersetCard.mpr ⟨subset_univ _, hs⟩
  exact (mem_faces.mp hm).2

omit [Fintype I] in
private theorem diff_diff {S T : Finset I} (h : T ⊆ S) : S \ (S \ T) = T := by
  ext i
  simp only [mem_sdiff]
  exact ⟨fun e => by_contra fun ne => e.2 ⟨e.1, ne⟩,
    fun hi => ⟨h hi, fun e => e.2 hi⟩⟩

omit [Fintype I] in
theorem interval_card {S T : Finset I} {k : ℕ} (h : T ⊆ S) (hk : k ≤ S.card) :
    ((S.powersetCard k).filter (fun A => T ⊆ A)).card =
      (S.card - T.card).choose (S.card - k) := by
  have eq : ((S \ T).powersetCard (S.card - k)).card =
      (S.card - T.card).choose (S.card - k) := by
    rw [card_powersetCard, card_sdiff_of_subset h]
  rw [← eq]
  refine card_bij (fun A _ => S \ A) ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (Subset.refl _) h2,
      by rw [card_sdiff_of_subset h3, h4]⟩
  · intro A hA B hB e
    simpa only [diff_diff (mem_powersetCard.mp (mem_filter.mp hA).1).1,
      diff_diff (mem_powersetCard.mp (mem_filter.mp hB).1).1] using
      congrArg (fun U => S \ U) e
  · intro B hB
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
    have hbs := hs.trans sdiff_subset
    refine ⟨S \ B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩,
      diff_diff hbs⟩
    · rw [card_sdiff_of_subset hbs, hc]
      omega
    · intro i hi
      exact mem_sdiff.mpr ⟨h hi, fun he => (mem_sdiff.mp (hs he)).2 hi⟩

variable {D : Points W b → I → I → ℝ} {f : (I → ℝ) →ₗ[ℝ] ℝ} {d : ℕ}

theorem Directions.count (hd : Directions D) (hf : Good D f) (hW : NoRay W)
    (hg : Generic W b) (hdim : finrank ℝ W = d) {k : ℕ} (hk : k ≤ d) :
    num W b k = ∑ x : Points W b, (d - (incoming D f x).card).choose (d-k) := by
  let t (x : Points W b) :=
    ((active x.val).powersetCard k).filter (fun S => incoming D f x ⊆ S)
  have ht (x : Points W b) (S : Finset I) :
      S ∈ t x ↔ (incoming D f x ⊆ S ∧ S ⊆ active x.val) ∧ S.card = k := by
    simp only [t, mem_filter, mem_powersetCard]
    tauto
  have he : faces W b k = univ.biUnion t := by
    ext S
    rw [mem_faces, mem_biUnion]
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨x, hx, _⟩ := hd.partition hf hW S h
      exact ⟨x, mem_univ _, (ht x S).mpr ⟨hx, hs⟩⟩
    · rintro ⟨x, _, h⟩
      obtain ⟨⟨_, hx⟩, hs⟩ := (ht x S).mp h
      exact ⟨hs, x, hx⟩
  have hdis : (↑(univ : Finset (Points W b)) : Set (Points W b)).PairwiseDisjoint t := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro S hx hy
    have h := ((ht x S).mp hx).1
    exact ne ((hd.partition hf hW S ⟨x, h.2⟩).unique h ((ht y S).mp hy).1)
  rw [num, he, card_biUnion hdis]
  refine sum_congr rfl ?_
  intro x _
  have hd' : (active x.val).card = d := (hg.basis x.property).card.trans hdim
  have hsub : incoming D f x ⊆ active x.val := filter_subset _ _
  unfold t
  rw [interval_card hsub (hk.trans_eq hd'.symm), hd']

def contribution (d k j : ℕ) : ℕ := (d-j).choose (d-k) + j.choose (d-k)

theorem Generic.counts (hg : Generic W b) (hW : NoRay W)
    (hdim : finrank ℝ W = d) :
    ∃ j : Points W b → ℕ, (∀ x, j x ≤ d) ∧
      ∀ k ≤ d, 2 * num W b k = ∑ x, contribution d k (j x) := by
  obtain ⟨D, hd⟩ := hg.directions
  obtain ⟨f, hf⟩ := hd.objective
  have hc (x : Points W b) : (incoming D f x).card + (incoming D (-f) x).card = d :=
    (hf.complement x).trans ((hg.basis x.property).card.trans hdim)
  refine ⟨fun x => (incoming D f x).card, fun x => ?_, ?_⟩
  · exact le_of_add_le_left (hc x).le
  · intro k hk
    rw [two_mul, hd.count hf hW hg hdim hk]
    have e := hd.count hf.neg hW hg hdim hk
    rw [hd.count hf hW hg hdim hk] at e
    conv_lhs => rhs; rw [e]
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    have hdim' := hc x
    simp only [contribution, ← hdim', Nat.add_sub_cancel]

theorem incidence (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (k : ℕ) :
    (k+1) * num W b (k+1) ≤ (Fintype.card I - k) * num W b k := by
  let big := faces W b (k+1)
  let small := faces W b k
  have he (T : Finset I) (ht : T ∈ big) :
      ∑ S ∈ small, (if S ⊆ T then 1 else 0 : ℕ) = k+1 := by
    obtain ⟨htc, x, hx⟩ := mem_faces.mp ht
    have h : small.filter (fun S => S ⊆ T) = T.powersetCard k := by
      ext S
      simp only [small, mem_filter, mem_faces, mem_powersetCard]
      exact ⟨fun e => ⟨e.2, e.1.1⟩, fun e => ⟨⟨e.2, x, e.1.trans hx⟩, e.1⟩⟩
    rw [← card_filter, h, card_powersetCard, htc, Nat.choose_succ_self_right]
  have hb (S : Finset I) (hs : S ∈ small) :
      ∑ T ∈ big, (if S ⊆ T then 1 else 0 : ℕ) ≤ Fintype.card I - k := by
    have hsc := (mem_faces.mp hs).1
    have h : big.filter (fun T => S ⊆ T) ⊆ Sᶜ.image (fun i => insert i S) := by
      intro T ht
      obtain ⟨htb, hst⟩ := mem_filter.mp ht
      have htc := (mem_faces.mp htb).1
      have hlt : S ⊂ T := ssubset_iff_of_subset hst |>.mpr (by
        by_contra! hn
        have he : T ⊆ S := fun j hj => hn j hj
        have := card_le_card he
        omega)
      obtain ⟨i, hi, hiS⟩ := (ssubset_iff_of_subset hst).mp hlt
      apply mem_image.mpr
      refine ⟨i, mem_compl.mpr hiS, eq_of_subset_of_card_le (insert_subset hi hst) ?_⟩
      rw [card_insert_of_notMem hiS, hsc, htc]
    rw [← card_filter]
    exact (card_le_card h).trans (card_image_le.trans (by rw [card_compl, hsc]))
  calc
    _ = ∑ T ∈ big, ∑ S ∈ small, (if S ⊆ T then 1 else 0 : ℕ) := by
      rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]
      rfl
    _ = ∑ S ∈ small, ∑ T ∈ big, (if S ⊆ T then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ _S ∈ small, (Fintype.card I - k) := sum_le_sum hb
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

end RankCompetition.NR01.Odd.Slice

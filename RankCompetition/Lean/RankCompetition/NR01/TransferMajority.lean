module

public import RankCompetition.NR01.TransferFaceSupport

/-! In the balanced case the high-density configurations lie on
proper coordinate faces. Outside the four-point base every two
live labels occur together. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts
open RankCompetition.NR01.Odd

variable {n r : ℕ} {F : Fin n → Fin r → ℝ} {W : Finset (Fin n)}

lemma DenseSubset.count (h : DenseSubset F W) :
    W.card = allowance r * 2^(dim F W - 3) + 1 := by
  have hd := h.three
  have he : 2^(dim F W) = 2^(dim F W - 3)*8 := by
    rw [show (8:ℕ) = 2^3 by rfl,← pow_add,Nat.sub_add_cancel hd]
  have hl := h.lower
  have hu := h.upper
  rw [he,← mul_assoc] at hl hu
  omega

lemma DenseSubset.even (h : DenseSubset F W) (he : r%2 = 0) :
    W.card = 2^(dim F W - 1) + 1 ∧ 5 ≤ W.card := by
  have hd := h.three
  have hk : 2^(dim F W - 1) = 4 * 2^(dim F W - 3) := by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_add,show 2 + (dim F W - 3) = dim F W - 1 by omega]
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ dim F W - 1 by omega)
  rw [h.count,allowance,he,hk]
  rw [hk] at ht
  omega

lemma DenseSubset.majority (h : DenseSubset F W) (hw : W.card ≠ 4)
    {i} (hi : i ∈ labels F W) : 2 * (emptyAt F W i).card < W.card :=
  (h.half _ (filter_subset _ _) (live.less (mem_filter.mp hi).2)).resolve_right
    (fun he => hw he.2)

lemma DenseSubset.shared (h : DenseSubset F W) (hw : W.card ≠ 4)
    {i j} (hi : i ∈ labels F W) (hj : j ∈ labels F W) :
    ∃ x ∈ W, F x i ≠ 0 ∧ F x j ≠ 0 := by
  by_contra! he
  have hu : W ⊆ emptyAt F W i ∪ emptyAt F W j := by
    intro x hx
    by_cases hz : F x i = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hz⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,he x hx hz⟩)
  have hc := (card_le_card hu).trans (card_union_le _ _)
  have := h.majority hw hi
  have := h.majority hw hj
  omega

variable [NeZero n] {p : Pair n r} {e : Fin n → LiftVertices p}

theorem balanced_even (hn : 3 ≤ n) (hr : r < prediction n) (hs : 2 * finrank ℝ p.space = r + 2)
    (h : Visible p e) : ∃ W : Finset (Fin n),
      let F := fun x => (e x).val
      DenseSubset F W ∧ W.card = 2^(dim F W - 1) + 1 ∧ 5 ≤ W.card ∧
      dim F W < finrank ℝ p.space ∧
      (∃ i, ∀ x ∈ W, F x i = 0) ∧
      ∀ i ∈ labels F W, ∀ j ∈ labels F W, ∃ x ∈ W, F x i ≠ 0 ∧ F x j ≠ 0 := by
  obtain ⟨W,hw⟩ := density hn hr (by omega) h
  obtain ⟨he,h₅⟩ := hw.even (by omega)
  have hne : W.card ≠ 4 := by omega
  have ht := hw.strict hne
  have hl := (living_le e hw).2 hne
  have h₃ := hw.three
  refine ⟨W,hw,he,h₅,by omega,?_,fun _ hi _ hj => hw.shared hne hi hj⟩
  let F := fun x => (e x).val
  have hh : (labels F W).card < r := by
    change (labels F W).card < _ at hl
    omega
  have hu : ¬ univ ⊆ labels F W := fun hs' => hh.not_ge (by simpa using card_le_card hs')
  obtain ⟨i,_,hi⟩ := not_subset.mp hu
  exact ⟨i,fun x hx => by_contra fun hz => hi (mem_filter.mpr ⟨mem_univ _,x,hx,hz⟩)⟩

theorem balanced_odd (hn : 3 ≤ n) (hr : r < prediction n) (hs : 2 * finrank ℝ p.space = r + 3)
    (h : Visible p e) : ∃ W : Finset (Fin n),
      let F := fun x => (e x).val
      DenseSubset F W ∧ W.card = 3 * 2^(dim F W - 3) + 1 ∧
      dim F W < finrank ℝ p.space ∧
      (∃ i, ∀ x ∈ W, F x i = 0) ∧
      (W.card ≠ 4 → ∃ i j, i ≠ j ∧ ∀ x ∈ W, F x i = 0 ∧ F x j = 0) := by
  obtain ⟨W,hw⟩ := density hn hr hs.le h
  let F := fun x => (e x).val
  have ht := hw.labels_count
  have hl := (living_le e hw).1
  have h₃ := hw.three
  let S := (labels F W)ᶜ
  have he : S.card = r - (labels F W).card := by rw [card_compl,Fintype.card_fin]
  have hp : 0 < S.card := by
    change (labels F W).card ≤ _ at hl
    omega
  have hz (i) (hi : i ∈ S) (x) (hx : x ∈ W) : F x i = 0 :=
    by_contra fun h₀ => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,x,hx,h₀⟩)
  obtain ⟨i,hi⟩ := card_pos.mp hp
  dsimp only
  refine ⟨W,hw,?_,by omega,⟨i,hz i hi⟩,?_⟩
  · rw [hw.count,allowance,show r%2 = 1 by omega]
  intro hne
  have hu : (labels F W).card < 2 * (r+1-finrank ℝ p.space) := (living_le e hw).2 hne
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
  exact ⟨a,b,hab,fun x hx => ⟨hz a ha x hx,hz b hb x hx⟩⟩

end RankCompetition.NR01.Transfer.SpanCuts

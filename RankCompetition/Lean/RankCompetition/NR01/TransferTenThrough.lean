module

public import RankCompetition.NR01.OddTwelve
public import RankCompetition.NR01.TransferTenCounts

/-! Constraints through a fixed facet in dimension five.
The number of vertices on it is the number of incident
triples minus the number of incident pairs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}
  {D : Points W b → Fin 10 → Fin 10 → ℝ} {f : (Fin 10 → ℝ) →ₗ[ℝ] ℝ}

def fixedAt (W : Submodule ℝ (Fin 10 → ℝ)) (b : Fin 10 → ℝ) (a : Fin 10) :=
  univ.filter fun x : Points W b => a ∈ active x.val

@[simp] lemma mem_fixedAt {a : Fin 10} {x : Points W b} :
    x ∈ fixedAt W b a ↔ a ∈ active x.val := by simp [fixedAt]

theorem fixed_sum (hg : Generic W b) (hd : finrank ℝ W = 5) :
    ∑ a, (fixedAt W b a).card = Fintype.card (Points W b) * 5 := by
  simp only [fixedAt,card_filter]
  rw [sum_comm]
  have ha (x : Points W b) (_ : x ∈ univ) :
      ∑ i, (if i ∈ active x.val then 1 else 0 : ℕ) = 5 := by
    rw [← card_filter]
    rw [show univ.filter (fun i => i ∈ active x.val) = active x.val by ext; simp]
    exact (hg.basis x.property).card.trans hd
  rw [sum_congr rfl ha,sum_const,smul_eq_mul,card_univ]

theorem fixed_through (hD : Directions D) (hf : Good D f) (hW : NoRay W)
    (hg : Generic W b) (hd : finrank ℝ W = 5) (a : Fin 10) {k : ℕ} (hk : k ≤ 5) :
    through W b k a = ∑ x ∈ fixedAt W b a,
      (5 - (insert a (incoming D f x)).card).choose (5-k) := by
  let t (x : Points W b) :=
    ((active x.val).powersetCard k).filter (fun S => insert a (incoming D f x) ⊆ S)
  have ht (x : Points W b) (S : Finset (Fin 10)) :
      S ∈ t x ↔ (incoming D f x ⊆ S ∧ S ⊆ active x.val) ∧ S.card = k ∧ a ∈ S := by
    simp only [t,mem_filter,mem_powersetCard,insert_subset_iff]
    tauto
  have he : (faces W b k).filter (fun S => a ∈ S) = (fixedAt W b a).biUnion t := by
    ext S
    rw [mem_filter,mem_faces,mem_biUnion]
    constructor
    · rintro ⟨⟨hs,h⟩,ha⟩
      obtain ⟨x,hx,_⟩ := hD.partition hf hW S h
      exact ⟨x,mem_fixedAt.mpr (hx.2 ha),(ht x S).mpr ⟨hx,hs,ha⟩⟩
    rintro ⟨x,_,h⟩
    obtain ⟨⟨_,hx⟩,hs,ha⟩ := (ht x S).mp h
    exact ⟨⟨hs,x,hx⟩,ha⟩
  have hdis : (↑(fixedAt W b a) : Set (Points W b)).PairwiseDisjoint t := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro S hx hy
    have h := ((ht x S).mp hx).1
    exact ne ((hD.partition hf hW S ⟨x,h.2⟩).unique h ((ht y S).mp hy).1)
  trans ((faces W b k).filter (fun S => a ∈ S)).card
  · unfold through
    apply congrArg Finset.card
    ext S
    simp
  rw [he,card_biUnion hdis]
  refine sum_congr rfl ?_
  intro x hx
  have he' : (active x.val).card = 5 := (hg.basis x.property).card.trans hd
  have sub : insert a (incoming D f x) ⊆ active x.val :=
    insert_subset (mem_fixedAt.mp hx) (filter_subset _ _)
  unfold t
  have hq := interval_card sub (hk.trans_eq he'.symm)
  rw [he'] at hq
  refine Eq.trans ?_ hq
  apply congrArg Finset.card
  ext S
  simp

lemma insert_both (hf : Good D f) (hg : Generic W b)
    (hd : finrank ℝ W = 5) (a : Fin 10) (x : Points W b) (hx : x ∈ fixedAt W b a) :
    (insert a (incoming D f x)).card + (insert a (incoming D (-f) x)).card = 6 := by
  have ha := mem_fixedAt.mp hx
  have hh := (hf.complement x).trans ((hg.basis x.property).card.trans hd)
  have hne := hf x a ha
  have h : a ∈ incoming D (-f) x ↔ a ∉ incoming D f x := by
    simp only [incoming,mem_filter,ha,true_and,LinearMap.neg_apply,neg_pos,not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hne)
  by_cases hi : a ∈ incoming D f x
  · rw [insert_eq_of_mem hi,card_insert_of_notMem (mt h.mp (not_not.mpr hi))]
    omega
  rw [card_insert_of_notMem hi,insert_eq_of_mem (h.mpr hi)]
  omega

private lemma four_calc {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : i+j=6) :
    (5-i).choose (5-3) + (5-j).choose (5-3) =
      2 + (5-i).choose (5-2) + (5-j).choose (5-2) := by
  have hl : i ≤ 5 := by omega
  rw [show j = 6-i by omega]
  interval_cases i <;> decide

theorem fixed_count (hg : Generic W b) (hW : NoRay W) (hd : finrank ℝ W = 5) (a : Fin 10) :
    (fixedAt W b a).card + through W b 2 a = through W b 3 a := by
  obtain ⟨D,hD⟩ := hg.directions
  obtain ⟨f,hf⟩ := hD.objective
  have he : through W b 3 a + through W b 3 a =
      (∑ _x ∈ fixedAt W b a, 2) + through W b 2 a + through W b 2 a := by
    conv_lhs =>
      lhs
      rw [fixed_through hD hf hW hg hd _ (by decide)]
    conv_rhs =>
      lhs
      rhs
      rw [fixed_through hD hf hW hg hd _ (by decide)]
    rw [fixed_through hD hf.neg hW hg hd a (by decide : 3 ≤ 5),
      fixed_through hD hf.neg hW hg hd a (by decide : 2 ≤ 5),
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x hx =>
      four_calc (card_pos.mpr ⟨_,mem_insert_self _ _⟩)
        (card_pos.mpr ⟨_,mem_insert_self _ _⟩) (insert_both hf hg hd a x hx)
  rw [sum_const,smul_eq_mul] at he
  omega

theorem at_most_twenty (hg : Generic W b) (hW : NoRay W) (hd : finrank ℝ W = 5)
    (a : Fin 10) (ha : through W b 2 a ≤ 8) : (fixedAt W b a).card ≤ 20 := by
  have he := fixed_count hg hW hd a
  have hl := through_three W b a
  generalize through W b 2 a = k at *
  interval_cases k <;> norm_num [Nat.choose_two_right] at hl <;> omega

end RankCompetition.NR01.Odd.Ten.CapGeometry

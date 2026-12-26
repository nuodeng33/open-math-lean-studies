module

public import RankCompetition.NR01.TransferDensity

/-! Count live labels again using the dimension of the full lift.
A small subset with high span density must use fewer than twice
the maximum support size outside the four-point base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r}

lemma vertex_rank (p : Pair n r) (x : LiftVertices p) :
    finrank ℝ p.space ≤ (act p x).card + 1 := by
  let f := ((evalOn _ (act p x)).prod p.mass).comp p.space.subtype
  have hi : Function.Injective f := by
    intro a b he
    have hz : f (a-b) = 0 := by rw [map_sub,he,sub_self]
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply x.property.2
    · exact (p.dir_iff _).mpr ⟨p.space.sub_mem a.property b.property,congrArg Prod.snd hz⟩
    intro i hi
    exact congrFun (congrArg Prod.fst hz) ⟨i,hi⟩
  have hp := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,finrank_pi,Fintype.card_coe,Module.finrank_self] at hp
  exact hp

variable (e : Fin n → LiftVertices p) {W : Finset (Fin n)}

lemma local_vanishing (j : Fin n) :
    (labels (fun x => (e x).val) W).card ≤
      (vanishing (fun x => (e x).val) W j).card + (r+1-finrank ℝ p.space) := by
  let L := labels (fun x => (e x).val) W
  have hs : act p (e j) ⊆ vanishing (fun x => (e x).val) W j ∪ Lᶜ := by
    intro i hi
    by_cases hl : i ∈ L
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,mem_active.mp hi⟩)
    exact mem_union_right _ (mem_compl.mpr hl)
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_fin] at h
  have hu := card_le_univ L
  rw [Fintype.card_fin] at hu
  have hv := vertex_rank p (e j)
  change L.card ≤ _
  omega

lemma living_le (h : DenseSubset (fun x => (e x).val) W) :
    (labels (fun x => (e x).val) W).card ≤ 2 * (r + 1 - finrank ℝ p.space) ∧
    (W.card ≠ 4 → (labels (fun x => (e x).val) W).card < 2 * (r + 1 - finrank ℝ p.space)) := by
  let F := fun x => (e x).val
  let L := labels F W
  have hh (i) (hi : i ∈ L) : 2 * (emptyAt F W i).card < W.card ∨
      (emptyAt F W i).card = 2 ∧ W.card = 4 :=
    h.half _ (filter_subset _ _) (live.less (mem_filter.mp hi).2)
  have hW := h.four
  have hp : 0 < W.card := by omega
  have hn : L.Nonempty := by
    apply card_pos.mp
    have he : 2 * (dim F W-1) ≤ L.card := h.labels_count
    have ht : 3 ≤ dim F W := h.three
    omega
  let m := r + 1 - finrank ℝ p.space
  have ha : W.card * L.card ≤ ∑ i ∈ L, (emptyAt F W i).card + W.card*m := by
    have hk := sum_le_sum (fun j (_ : j ∈ W) => local_vanishing (W := W) e j)
    rw [sum_const,smul_eq_mul,sum_add_distrib,active_total,sum_const,smul_eq_mul] at hk
    exact hk
  have ht : 2*(W.card*L.card) ≤ 2*(∑ i ∈ L, (emptyAt F W i).card) + W.card*(2*m) := by
    linarith only [ha]
  constructor
  · have he := sum_le_sum (fun i (hi : i ∈ L) =>
      (show 2*(emptyAt F W i).card ≤ W.card by have := hh i hi;omega))
    rw [← mul_sum,sum_const,smul_eq_mul,mul_comm L.card] at he
    change L.card ≤ 2*m
    exact Nat.le_of_mul_le_mul_left (show W.card*L.card ≤ W.card*(2*m) by omega) hp
  intro hw
  have he := sum_lt_sum_of_nonempty hn (fun i hi =>
    (hh i hi).resolve_right (fun h' => hw h'.2))
  rw [← mul_sum,sum_const,smul_eq_mul,mul_comm L.card] at he
  change L.card < 2*m
  exact lt_of_mul_lt_mul_left (show W.card*L.card < W.card*(2*m) by omega) hp.le

end RankCompetition.NR01.Transfer.SpanCuts

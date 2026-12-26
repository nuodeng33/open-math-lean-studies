module

public import RankCompetition.NR01.TransferDense

/-! Double-count active incidences inside a minimal subset. Only
coordinates which are positive somewhere on the subset are charged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts

variable {I V : Type*} [Fintype I] {F : V → I → ℝ} {W : Finset V}
  {m : ℕ}

def labels (F : V → I → ℝ) (W : Finset V) := univ.filter (live F W)

def vanishing (F : V → I → ℝ) (W : Finset V) (x : V) :=
  (labels F W).filter fun i => F x i = 0

lemma active_total (F : V → I → ℝ) (W : Finset V) :
    ∑ x ∈ W, (vanishing F W x).card = ∑ i ∈ labels F W, (emptyAt F W i).card := by
  simp only [vanishing,emptyAt,card_filter]
  exact sum_comm

lemma Minimal.count (h : Minimal F m W) (h₃ : Three F) (hm : 3 ≤ m)
    (hc : ∀ x ∈ W, dim F W ≤ (vanishing F W x).card + 1) :
    2 * (dim F W - 1) ≤ (labels F W).card := by
  have hh (i) (hi : i ∈ labels F W) : 2 * (emptyAt F W i).card ≤ W.card := by
    have hl : live F W i := (mem_filter.mp hi).2
    have he := h.half h₃ hm (filter_subset _ _) hl.less
    unfold emptyAt
    omega
  have he := sum_le_sum hh
  rw [← mul_sum,← active_total,sum_const,smul_eq_mul] at he
  have hx := sum_le_sum (s := W) (f := fun _ => dim F W - 1) (g := fun x => (vanishing F W x).card)
    (fun x hx => by have := hc x hx;omega)
  rw [sum_const,smul_eq_mul] at hx
  have ht := (Nat.mul_le_mul_left 2 hx).trans he
  rw [mul_comm W.card,← mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_right ht (by have := h.1.1;omega)

lemma Minimal.strict (h : Minimal F m W) (h₃ : Three F) (hm : 3 ≤ m) (hw : W.card ≠ 4)
    (hc : ∀ x ∈ W, dim F W ≤ (vanishing F W x).card + 1) :
    2 * (dim F W - 1) < (labels F W).card := by
  have hh (i) (hi : i ∈ labels F W) : 2 * (emptyAt F W i).card < W.card := by
    have hl : live F W i := (mem_filter.mp hi).2
    have he := h.half h₃ hm (filter_subset _ _) hl.less
    unfold emptyAt
    omega
  have hn : (labels F W).Nonempty := by
    apply card_pos.mp
    have := h.count h₃ hm hc
    have hw := h.1.1
    have := h₃ W (by omega)
    omega
  have he := sum_lt_sum_of_nonempty hn hh
  rw [← mul_sum,← active_total,sum_const,smul_eq_mul] at he
  have hx := sum_le_sum (s := W) (f := fun _ => dim F W - 1) (g := fun x => (vanishing F W x).card)
    (fun x hx => by have := hc x hx;omega)
  rw [sum_const,smul_eq_mul] at hx
  have ht := (Nat.mul_le_mul_left 2 hx).trans_lt he
  rw [mul_comm W.card,← mul_assoc] at ht
  exact lt_of_mul_lt_mul_right ht (Nat.zero_le _)

end RankCompetition.NR01.Transfer.SpanCuts

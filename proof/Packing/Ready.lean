module

public import Packing.Slack

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Specialization AlgebraicBoundary

namespace Scale

variable {m h t r n : ℕ} {fees : ℕ → ℕ} {initial : ℕ → Finset ℕ}
  {states : ℕ → Finset ℕ → Prop}

def available (m h t : ℕ) (fees : ℕ → ℕ) :=
  (Finset.range (cut m h)).filter fun i => start m h ≤ i ∧ fees i < allowance m h t

theorem enough (e : Efficient m r h t) (le : n ≤ m) (later : 2*(m-n) ≤ first m h)
    (paid : r + (∑ i ∈ Finset.range n, fees i) ≤ totalCost n) :
    3*first m h ≤ 4*(available m h t fees).card := by
  let A := available m h t fees
  let F := (Finset.range n).filter fun i => allowance m h t ≤ fees i
  have fee := cost_mono le
  have bound : F.card*allowance m h t ≤ totalCost m-r := by
    calc
      _ = ∑ _ ∈ F, allowance m h t := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ F, fees i := Finset.sum_le_sum fun _ hj => (Finset.mem_filter.mp hj).2
      _ ≤ ∑ i ∈ Finset.range n, fees i := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ _ := by omega
  have few : 4*F.card ≤ first m h := by
    apply Nat.le_of_mul_le_mul_right _ e.slot_pos
    rw [mul_assoc]
    have := e.fee_linear (by omega)
    omega
  have late : cut m h ≤ n := by unfold cut;omega
  have cover : Finset.range (cut m h) ⊆ Finset.range (start m h) ∪ A ∪ F := by
    intro j hj
    rcases lt_or_ge j (start m h) with l|l
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr l))
    rcases lt_or_ge (fees j) (allowance m h t) with low|high
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,l,low⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.range_mono late hj,high⟩)
  have cmp := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))
  rw [Finset.card_range,Finset.card_range] at cmp
  have := e.before
  change 3*first m h ≤ 4*A.card
  omega

theorem unavoidable (e : Efficient m r h t) (le : n ≤ m) (later : 2*(m-n) ≤ first m h)
    (paid : r + (∑ i ∈ Finset.range n, fees i) ≤ totalCost n)
    (game : Branches n r fees initial states) {D A : Finset ℕ} (hit : states (cut m h) D)
    (sub : A ⊆ D) (high : ∀ a ∈ A, r < a) {u H : ℕ} (sz : u ≤ A.card)
    (fits : 2*u ≤ first m h) (large : (totalCost m-r)*(1+3*H) < u^2) :
    Repeated A H := by
  have stop : cut m h ≤ n := by unfold cut;omega
  have eq : cut m h+(n-cut m h) = n := Nat.add_sub_of_le stop
  have constraint := game.cut _ _ eq _ hit 0 (Nat.zero_le _)
  simp only [Finset.range_zero,Finset.sum_empty] at constraint
  have budget := cost_mono le
  exact forced_repetition constraint sub high sz (e.reserve (by omega) later fits)
    (by rw [eq];omega) large

end Scale

end
end MultiplicationBudget.Packing

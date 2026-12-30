module

public import LogRank.HaloDegreeStep
import Mathlib.Combinatorics.Colex

/-! Order square-free monomials by degree and then by their binary code.
The key grows by a fixed amount on insertion of a new index. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset

variable {n : ℕ} {S T : Finset (Fin n)} {i : Fin n}

def binaryIndex (S : Finset (Fin n)) := ∑ i ∈ S, 2 ^ i.val

private theorem binaryIndex_injective : Function.Injective (binaryIndex (n := n)) := by
  intro S T he
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hf : S.map e = T.map e := by
    apply Finset.geomSum_injective (n := 2) le_rfl
    simp only [sum_map]
    exact he
  exact Finset.map_injective e hf

private theorem binaryIndex_bound (S : Finset (Fin n)) : binaryIndex S ≤ binaryIndex (univ : Finset (Fin n)) :=
  sum_le_sum_of_subset (subset_univ S)

def stamp (S : Finset (Fin n)) : ℕ := S.card * (binaryIndex (univ : Finset (Fin n)) + 1) + binaryIndex S

theorem stamp_lt_card (h : S.card < T.card) : stamp S < stamp T := by
  let N := binaryIndex (univ : Finset (Fin n)) + 1
  have hs : binaryIndex S < N := Nat.lt_succ_of_le (binaryIndex_bound S)
  have hh := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hh
  exact (Nat.add_lt_add_left hs _).trans_le (hh.trans (Nat.le_add_right _ _))

theorem card_le_stamp (h : stamp S ≤ stamp T) : S.card ≤ T.card :=
  le_of_not_gt fun he => h.not_gt (stamp_lt_card he)

theorem stamp_injective : Function.Injective (stamp (n := n)) := by
  intro S T he
  have hc := le_antisymm (card_le_stamp he.le) (card_le_stamp he.ge)
  rw [stamp,stamp,hc,add_right_inj] at he
  exact binaryIndex_injective he

private theorem stamp_insert (hi : i ∉ S) :
    stamp (insert i S) = stamp S + (binaryIndex (univ : Finset (Fin n)) + 1 + 2 ^ i.val) := by
  rw [stamp,stamp,card_insert_of_notMem hi,Nat.succ_mul]
  have ha : binaryIndex (insert i S) = 2 ^ i.val + binaryIndex S := sum_insert hi
  rw [ha]
  omega

theorem stamp_insert_lt (h : stamp S < stamp T) (hs : i ∉ S) (ht : i ∉ T) :
    stamp (insert i S) < stamp (insert i T) := by
  rw [stamp_insert hs,stamp_insert ht]
  exact Nat.add_lt_add_right h _

end LogRank.Layers

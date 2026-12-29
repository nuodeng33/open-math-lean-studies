module

public import LogRank.SliceSpectrum

/-! A large fiber has few projections of relative size below seven eighths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


theorem small_loss (h : 8^n ≤ 2^a * 7^n) : n ≤ 8*a := by
  by_contra! hn
  have ht : 2^a * 7^(8*a) ≤ 8^(8*a) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hi : 2^a * 7^n < 8^n := by
    clear h
    induction n, hn using Nat.le_induction with
    | base =>
      rw [pow_succ,← mul_assoc,pow_succ]
      exact (Nat.mul_le_mul_right _ ht).trans_lt
        (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity))
    | succ n _ ih =>
      rw [pow_succ,← mul_assoc,pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le ih (by decide) (by decide)
  exact hi.not_ge h

variable (C : (Fin q → X) → J) [Fintype X]

theorem paint [Nonempty X] [Fintype J] (hc : Fintype.card J ≤ 2^a) :
    ∃ c, (lost C c).card ≤ 8*a := by
  let : Nonempty J := ⟨C (fun _ => Classical.choice ‹Nonempty X›)⟩
  obtain ⟨c,hh⟩ := Periods.largest C
  rw [Fintype.card_fun,Fintype.card_fin] at hh
  refine ⟨c,small_loss ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := q) (Fintype.card_pos (α := X)))
  have hs := hh.trans (Nat.mul_le_mul_right _ hc)
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [mul_left_comm, mul_assoc]
  exact Nat.mul_le_mul_left _ (pricing C c)

theorem visible_size (c : J) {i : Fin q} (hi : i ∉ lost C c) :
    7*Fintype.card X ≤ 8*(footprint C c i).card :=
  le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)

end LogRank.Slice

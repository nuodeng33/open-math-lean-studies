module

public import LogRank.CascadeRule

/-! At each rank level only the current cost is charged. Both orientations pass the same hereditary rule to the next level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

theorem Level.halve (hc : Level a p r k c) (hc' : 0 < c) (hl : n ≤ 2*k) (hj : n ≤ a*4^j) :
    Level a p r n (spend p j+height r+c) := by
  intro X Y _ _ f h hr hn
  by_cases he : (bitMatrix f).rank ≤ spend p j + 1
  · have := height_pos r
    exact (computes_rank_succ f).weaken (by omega)
  apply (reduced_computes f).mp
  have hd : Direction (reduced f) (((bitMatrix (reduced f)).rank+1)/2) (2^spend p j) :=
    h ⟨representative f,representative_injective f⟩
      ⟨representative (Function.swap f),representative_injective _⟩ j
      (show (bitMatrix (reduced f)).rank ≤ a*4^j+1 by rw [reduced_rank];omega)
      (show spend p j+1 < (bitMatrix (reduced f)).rank by rw [reduced_rank];omega)
  have hq : ((bitMatrix (reduced f)).rank+1)/2 ≤ r := by rw [reduced_rank];omega
  have hw : ((bitMatrix (reduced f)).rank+1)/2 ≤ k+1 := by rw [reduced_rank];omega
  have ha : 2^spend p j*(r+1) ≤ 2^(spend p j+height r) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height _)
  have hb : 2^(bitMatrix f).rank < 2^(r+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rcases hd with hl|hl
  · exact hl.compute (Nat.two_pow_pos _) ((row_card f).trans_lt hb) ha _
      (fun S hS => hc (Rule.strip (Rule.reduce h) S) (le_trans hS hq) (le_trans hS hw))
  exact (hl.compute (Nat.two_pow_pos _) ((column_card f).trans_lt hb) ha _
    (fun S hS => hc (Rule.strip (Rule.swap (Rule.reduce h)) S) (le_trans hS hq) (le_trans hS hw))).swap

end LogRank.Cascade

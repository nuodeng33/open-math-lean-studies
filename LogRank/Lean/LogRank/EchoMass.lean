module

public import LogRank.EchoPatch

/-! Sum the exact area bounds over the observed traces only. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X] [Fintype Y] {U : Finset X}

private theorem strip (hs : Stable f d a) {B : Finset Y}
    (hb : Fintype.card Y ≤ s * B.card)
    (w : Bool) (he : ∀ x ∈ U, ∀ y ∈ B, f x y = w) :
    U.card * (bitMatrix f).rank ^ a ≤ s * Fintype.card X := by
  have hc : (bitMatrix (block f U B)).rank ≤ 1 :=
    rank_constant _ (b := if w then 1 else 0) fun i j => by simp [block,he i i.property j j.property]
  have h : U.card*B.card*(bitMatrix f).rank^a ≤ Fintype.card X * Fintype.card Y := by
    have hh : stableRank (block f U B) ≤ 1 := max_le le_rfl hc
    have hx := (hs.rank U B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
    rw [one_pow,mul_one] at hx
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans hx
  let _ := hs.right
  have hv : 0 < B.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hb)
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [Nat.mul_right_comm U.card,mul_comm s,mul_assoc (Fintype.card X)]
  exact h.trans (Nat.mul_le_mul_left _ hb)

theorem covered {w : Bool} (hs : Stable f d a) {L : Finset I} {J : I → Finset X}
    (h : U ⊆ L.biUnion J)
    (hp : ∀ i ∈ L, ∃ B : Finset Y, Fintype.card Y ≤ s*B.card ∧
      ∀ x ∈ J i, ∀ y ∈ B, f x y = w) :
    U.card * (bitMatrix f).rank^a ≤ (s * L.card) * Fintype.card X := by
  apply (Nat.mul_le_mul_right _ ((card_le_card h).trans card_biUnion_le)).trans
  rw [sum_mul]
  have hh (i : I) (hi : i ∈ L) :
      (J i).card * (bitMatrix f).rank ^ a ≤ s * Fintype.card X := by
    obtain ⟨B,hB,he⟩ := hp i hi
    exact strip hs hB w he
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm L.card]

end LogRank.Echo

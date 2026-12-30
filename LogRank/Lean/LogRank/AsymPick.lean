module

public import LogRank.AsymRoom

/-! The cost of clipping the anchor set leaves the opposite loss unchanged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Matrix Jet Rounds Compression Grade Blend
set_option exponentiation.threshold 10000

open Abundant StatePick
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- Extract many columns with a common nearly constant value on a single set.
The entire charge for choosing that set goes to the row side. -/
theorem pick_columns (hb : 32 ≤ b) (hB : b ≤ B) (ha : a ≤ 2^(B^1029+2))
    (z : Matrix X X ℝ) (P : X → Finset Y)
    (hh : ∀ i, Fintype.card Y ≤ 2^(b^1029)*(P i).card)
    (hz : ∀ i, z i ⬝ᵥ z i ≤ 1) (hr : z.rank ≤ 2^(320*B^1177)) (ht : Tests f z P 2) :
    ∃ (T : Finset X) (w : Bool), Fintype.card X ≤ 2^(B^2210)*T.card ∧
      Fintype.card Y ≤ 2^(b^1029+3)*(bad (Function.swap f) T a w).card := by
  have he := (view z univ).lower (avg_bounded hz _) ((avg_rank z _).trans hr)
  have he' : -(view z univ).val ≤ ((320*B^1177:ℕ):ℝ)+1 := by linarith only [he]
  obtain ⟨T,_,hn,hw,hu⟩ := choose_set hz univ_nonempty (by decide : 0 < 2) he' (B^1029+2)
  have h₀ := cost_le (hb.trans hB)
  rw [card_univ] at hw
  have hx := hw.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h₀))
  have hq : b^1029+2 ≤ B^1029+2 := Nat.add_le_add_right (Nat.pow_le_pow_left hB _) _
  by_contra! hs
  apply conflict hn hu ht (fun i _ => hh i) _ hq ha
  intro w
  have hh' := hs T w hx
  rw [pow_add,mul_comm (2^(b^1029))] at hh'
  exact hh'.le

end LogRank.Asym

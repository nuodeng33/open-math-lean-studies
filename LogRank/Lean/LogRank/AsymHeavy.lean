module

public import LogRank.AsymFit
public import LogRank.AsymPick

/-! The column loss uses the small base even when the row dilation is large. -/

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

theorem Capacity.card (h : Capacity n k v b) (hr : r+1 ≤ b^n) :
    2*(r+1) ≤ 2^((v^n)^1029+2) := by
  have ht := h.support.two
  have hx := width_to_cap h.two (by omega : n ≤ b) hr
  apply (Nat.mul_le_mul_left 2 hx).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by
    have hh := (Nat.pow_le_pow_left h.larger 3).trans
      (Nat.pow_le_pow_right (by have := h.two.trans h.larger; omega) (by decide : 3 ≤ 1029))
    omega)

/-- The short side pays for column selection, including all losses from the repeated tests. -/
theorem heavy (h : Capacity n k v b) (hr : (commMatrix f).rank ≤ r)
    (hs : r+1 ≤ b^n) :
    ∃ (T : Finset X) (w : Bool), Fintype.card X ≤ 2^((v^n)^2210)*T.card ∧
      Fintype.card Y ≤ 2^(b^1029+3)*(bad (Function.swap f) T (2*(r+1)) w).card := by
  obtain ⟨Z,_,w,P,C,ht,hC,hf⟩ := fit h ((Nat.add_le_add_right hr 1).trans hs)
  have hh := h.length
  have h₀ : lastLength n k ≤ v^n := le_trans (by omega) h.larger
  obtain ⟨z,hz,hz',hp⟩ := terminal (h.support.big.trans h.larger) h₀ hC hf
  exact pick_columns h.support.big h.larger (h.card hs) z P
    (every_row h.two h.count ht) hz hz' hp

end LogRank.Asym

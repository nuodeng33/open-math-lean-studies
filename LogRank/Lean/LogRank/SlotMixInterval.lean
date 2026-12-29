module

public import LogRank.SlotMixProtocol

/-! No gaps between tested rank budgets, with exact integer constants. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

theorem interval (hr : limit 16 ≤ r) :
    ∃ n, 16 ≤ n ∧ limit n ≤ r ∧ r < limit (n+1) := by
  have h : ∃ j : ℕ, r < limit (16+j+1) :=
    ⟨r,lt_trans (by omega) (below_limit _)⟩
  refine ⟨16 + Nat.find h,by omega,?_,Nat.find_spec h⟩
  by_cases hz : Nat.find h = 0
  · simpa only [hz,add_zero] using hr
  have hv := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  rw [show 16 + (Nat.find h - 1) + 1 = 16 + Nat.find h by omega] at hv
  exact le_of_not_gt hv

def demand (r : ℕ) := (r+1)*height (r+1)^2

theorem next (n : ℕ) : letters (n+1) = letters n * 2^4 := by
  rw [letters,letters,mul_add,mul_one,pow_add]

theorem at_cap (hn : 16 ≤ n) (hr : r < limit (n+1)) :
    demand r ≤ 2^70 * letters n^4 := by
  have hi : r+1 ≤ limit (n+1) := hr
  have hh := (height_mono hi).trans (height_limit (by omega))
  apply (Nat.mul_le_mul hi (Nat.pow_le_pow_left hh 2)).trans
  calc
    _ = 20^2 * (limit (n+1) * (n+1)^2) := by ring
    _ ≤ 20^2 * (2^45 * letters (n+1)^4) := Nat.mul_le_mul_left _ (size_bound (n+1))
    _ ≤ _ := by
      rw [next,mul_pow]
      have h : 20^2 * 2^45 * (2^4)^4 ≤ (2:ℕ)^70 := by decide
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (letters n^4) h)

end LogRank.SlotMix

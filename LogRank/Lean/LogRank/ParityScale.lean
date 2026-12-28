module

public import LogRank.ParityTensor
public import LogRank.ParityFailure

/-! Two-sided size estimates for both the actual sign matrix and the Boolean matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open LogRankConjecture

theorem size_letters (n : ℕ) : 2 ≤ letters n := by
  unfold letters alphabet
  have hp := side_pos n
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  omega

theorem low_height (n : ℕ) : 2^n + 1 ≤ height (commMatrix (table n)).rank := by
  have h : 2^(2^n) ≤ (commMatrix (table n)).rank :=
    (Nat.pow_le_pow_left (size_letters n) _).trans (tensor_floor n _ (letters_pos n))
  have he := height_mono h
  rwa [height,Nat.log_pow (by decide : 1 < 2)] at he

theorem second_height (n : ℕ) : n ≤ height (H (table n)) := by
  have he : height (commMatrix (table n)).rank ≤ H (table n) := height_mono (le_max_left _ _)
  have hf := height_mono ((Nat.le_succ _).trans ((low_height n).trans he))
  rw [height,Nat.log_pow (by decide : 1 < 2)] at hf
  exact (Nat.le_succ _).trans hf

theorem actual_upper (hn : 0 < n) : H (table n) ≤ 40*n*2^n :=
  (panel_ranks n).2.trans (cap_height hn)

theorem raw_price (n : ℕ) : 2*n*3^n ≤ side n - 2 := by
  have hi : 1 ≤ 3^n := Nat.one_le_pow _ _ (by decide)
  rw [side,show 3^n*(2*(n+1)) = 2*n*3^n+2*3^n by ring]
  omega

end LogRank.ParityGrid

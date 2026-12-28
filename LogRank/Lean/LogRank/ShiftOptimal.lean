module

public import LogRank.ShiftExample

/-! Sharpness for row descriptions, with a linear reverse message on the same examples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


theorem example_price (d n : ℕ) :
    detCommComplexity (exampleTable (d := d) (n := n)) ≤ d*n+1 := by
  apply Computes.cost_le
  apply computes_column_count
  exact (Fintype.card_range_le _).trans_eq (column_size d n)

/-- No smaller integer exponent works for the logarithm of the number of rows.
The example itself can be computed cheaply by transmitting the column. -/
theorem optimal {j : ℕ} (hj : j < d) (B N : ℕ) :
    ∃ n ≥ N, ∃ f : Blocks d n → (Vars d n → ZMod 2) → Bool,
      PolynomialRows d f ∧ (commMatrix f).rank ≤ 2^(d*n) ∧
      2 ^ (B * (height (commMatrix f).rank + 1)^j) < profiles f ∧
      detCommComplexity f ≤ d*n+1 := by
  let n := B*(d+2)^j+N+1
  have hn : 0 < n := by unfold n; omega
  refine ⟨n,by unfold n; omega,exampleTable,poly_table _ _,rank_table _ _,?_,example_price _ _⟩
  rw [exact_profiles]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have hh := height_mono (rank_table d n)
  rw [show height (2^(d*n)) = d*n+1 by rw [height,Nat.log_pow (by decide)]] at hh
  have hb : height (commMatrix (exampleTable (d := d) (n := n))).rank + 1 ≤ (d+2)*n := by
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ B * ((d+2)*n)^j := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hb j)
    _ = B*(d+2)^j*n^j := by rw [mul_pow,mul_assoc]
    _ < n*n^j := Nat.mul_lt_mul_of_pos_right (by unfold n; omega) (by positivity)
    _ ≤ n^d := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hn hj

end LogRank.Translates

module

public import LogRank.ShiftWeight
public import LogRank.ShiftOptimal

/-! Upper and lower profile counts under the same real rank cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {σ : Type} [Fintype σ] {g : X → (σ → ZMod 2) → Bool}
variable {n : ℕ}

theorem scale_bits (hd : 1 ≤ d) (hn : 1 ≤ n) (hh : h ≤ d*n + 1) :
    bits (2*h+d) d ≤ (15*n)^d := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < d^d)
  apply (entropy_bits (by omega : d ≤ 2*h+d)).trans
  rw [← mul_pow]
  have hm : d ≤ d*n := Nat.le_mul_of_pos_right _ hn
  apply Nat.pow_le_pow_left
  rw [mul_assoc,Nat.mul_comm n d]
  omega

theorem scaled_profiles (hg : PolynomialRows d g)
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hr : (commMatrix g).rank ≤ 2^(d*n)) :
    profiles g ≤ 2 ^ (15*n)^d := by
  have hh := height_mono hr
  rw [show height (2^(d*n)) = d*n+1 by rw [height,Nat.log_pow (by decide)]] at hh
  exact (binary_count hg).trans (Nat.pow_le_pow_right (by decide) (scale_bits hd hn hh))

/-- Under the same real rank cap, the worst log row count lies between
n^d and (15 n)^d uniformly in both positive parameters. -/
theorem comparison (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (∀ {V W : Type} [Fintype V] [Fintype W] (f : V → (W → ZMod 2) → Bool),
      PolynomialRows d f → (commMatrix f).rank ≤ 2^(d*n) →
      profiles f ≤ 2 ^ (15*n)^d ∧ detCommComplexity f ≤ (15*n)^d + 1) ∧
    (∃ f : Blocks d n → (Vars d n → ZMod 2) → Bool,
      PolynomialRows d f ∧ (commMatrix f).rank ≤ 2^(d*n) ∧
      profiles f = 2 ^ (n^d) ∧ detCommComplexity f ≤ d*n + 1) := by
  refine ⟨?_,exampleTable,poly_table _ _,rank_table _ _,exact_profiles _ _,example_price _ _⟩
  intro V W _ _ f hf hr
  have h := scaled_profiles hf hd hn hr
  exact ⟨h,(computes_row_count f h).cost_le⟩

end LogRank.Translates

module

public import LogRank.GridBlockPrice

/-! A full deterministic protocol always leaves positive even-grid bias. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem fraction_cost {A : Finset X} {B : Finset Y}
    (h : Fintype.card X * Fintype.card Y ≤ m * (A.card*B.card)) :
    1 ≤ (m:ℝ) * (frac A * frac B) := by
  unfold frac
  rw [div_mul_div_comm,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem computed_price {f : X → Y → Bool} (h : Computes f k) (ht : Even t) :
    1 ≤ (2:ℝ)^((k+1)*t) * moment f t := by
  obtain ⟨A,_,B,_,_,_,hsize,b,hf⟩ := large_block_of_two_covers
    (by positivity : 0 < 2^k+2^k) (h.covers false) (h.covers true) univ univ
  rw [card_univ,card_univ,← Nat.mul_two,← pow_succ] at hsize
  have he := pow_le_pow_left₀ (by norm_num) (fraction_cost hsize) t
  rw [one_pow,mul_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (block_le hf ht) (by positivity))

open LogRankConjecture in
theorem protocol_price (f : X → Y → Bool) (ht : Even t) :
    1 ≤ (2:ℝ)^((detCommComplexity f+1)*t) * moment f t :=
  computed_price (computes_min f) ht

end LogRank.ParityGrid

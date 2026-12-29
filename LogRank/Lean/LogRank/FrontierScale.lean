module

public import LogRank.FrontierSizes

/-! Select the remaining depth by bracketing a rational multiple of rank with powers of two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem dyadic (hh : 0 < u) (ha : u ≤ a) :
    ∃ b : ℕ, 0 < b ∧ a < u*2^b ∧ u*2^b ≤ 2*a := by
  have h : 0 < a/u := Nat.div_pos ha hh
  refine ⟨height (a/u),height_pos _,?_,?_⟩
  · rw [mul_comm,← Nat.div_lt_iff_lt_mul hh]
    exact lt_two_height _
  rw [height,pow_succ',mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.ne')).trans
    (Nat.mul_div_le _ _))

theorem exponent (hh : 2^b ≤ 2^n) : b ≤ n :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh

theorem coarse (hh : 8 ≤ k) (hk : 2*k ≤ 2^n) :
    ∃ b : ℕ, 0 < b ∧ b ≤ n ∧ 7*k ≤ 8*2^b ∧ 4*2^b ≤ 7*k := by
  obtain ⟨b,hb,h₁,h₂⟩ := dyadic (by decide : 0 < 8) (show 8 ≤ 7*k by omega)
  exact ⟨b,hb,exponent (by omega),h₁.le,by omega⟩

theorem room (n k : ℕ) : slope n k ≤ 65536*(n+1)*width n := by
  have hw := Nat.le_mul_of_pos_left (width n) (Nat.succ_pos n)
  change width n ≤ (n+1)*width n at hw
  have hn := Nat.le_mul_of_pos_right (n+1) (by have := width_lb n;omega : 0 < width n)
  rw [mul_assoc]
  unfold slope lost
  omega

end LogRank.Frontier

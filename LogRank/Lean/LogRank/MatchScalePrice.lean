module

public import LogRank.MatchScaleBounds

/-! The amplification cost of a matched witness and the independent
response of the same set of positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}


theorem match_cost (h : Room d e t) (a : ℕ) :
    1/(t:ℝ)^((2*d+4)*(d*a)) * (2*((t^d:ℕ):ℝ)^2)^((d+1)*a) ≤ 1/2^(d*a) := by
  have ht := h.real
  have hp : 0 < (t:ℝ) := by linarith only [ht]
  have he : (d+1)*a + d*a ≤ 2*(2*d*a) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 d a]
    have := Nat.mul_le_mul_right a h.order
    omega
  have hh : (2:ℝ)^((d+1)*a+d*a) ≤ (t:ℝ)^(2*d*a) := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [ht]) _
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one_div,le_div_iff₀ (by positivity),
    Nat.cast_pow,mul_pow,← pow_mul,← pow_mul,mul_right_comm,← pow_add]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
  rw [← pow_add]
  ring

theorem independent_cost (h : Room d e t) (ha : 0 < a) :
    (2:ℝ)^((d+1)*a) * (2*(1/(t:ℝ)^((2*d+28)*(d*a)))) ≤
      1/(t:ℝ)^((2*d+4)*(d*a)) * (1/(t:ℝ)^(22*(d*a))) := by
  have ht := h.real
  have hp : 0 < (t:ℝ) := by linarith only [ht]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [ht] : 2 ≤ (t:ℝ)) ((d+1)*a+1)
  rw [← mul_assoc,← pow_succ,mul_one_div,div_mul_div_comm,one_mul,← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [← pow_add]
  apply pow_le_pow_right₀ (by linarith only [ht])
  have hu := Nat.mul_le_mul_right a h.order
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_mul]
  omega

end LogRank.MatchScale

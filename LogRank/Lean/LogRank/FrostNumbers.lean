module

public import LogRank.FrostCold

/-! Absorb the cost of expanding all subsets in the smaller base used by rank descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}


variable {b : ℕ}

theorem depth_charge (h : Room d e b) : (2:ℝ)^length d ≤ b := by
  have hh : length d ≤ MatchScale.height d e := by
    unfold MatchScale.height
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans h.depth

theorem mix_charge (h : Room d e b) (ht : t = b^(8*d)) (ha : 0 < a) :
    ((2:ℝ)^(length d*(d*a)))^2 * (2^((d+1)*a+1) * (1/(t:ℝ)^(4*a))) ≤
      1/(b:ℝ)^(27*(d*a)) := by
  have hb : 2 ≤ (b:ℝ) := le_trans (by norm_num) h.real
  have h₁ : 1 ≤ (b:ℝ) := by linarith only [hb]
  have h₀ : 0 < (b:ℝ) := lt_of_lt_of_le zero_lt_one h₁
  have hd := h.order
  have hN : (d+1)*a+1 ≤ 3*(d*a) := by
    have := Nat.mul_le_mul_right a hd
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hs := (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2) hb ((d+1)*a+1)).trans
    (pow_le_pow_right₀ h₁ hN)
  rw [pow_mul (2:ℝ)]
  have hk := pow_le_pow_left₀ (by positivity) (depth_charge h) (d*a)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hk 2)
    (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [ht,Nat.cast_pow,← pow_mul,← mul_assoc,← pow_add,mul_one_div,
    ← pow_mul,div_eq_div_iff (by positivity) (by positivity),one_mul,← pow_add]
  congr 1
  ring

theorem rare_charge (h : Room d e b) (ht : t = b^(8*d))
    (ha : (a:ℝ) ≤ (t:ℝ)^(2*d+1)) :
    2*exp (-(t:ℝ)^(2*d+3)) ≤ 1/(b:ℝ)^(27*(d*a)) := by
  have hb : 1 ≤ (b:ℝ) := le_trans (by norm_num) h.real
  have hp := h.pos
  have hh : b ≤ t := (power_ge h).trans_eq ht.symm
  refine (rare (raise_base h hh) ha).trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_right₀ hb (Nat.mul_le_mul_right (d*a) (show 27 ≤ 2*d+28 by omega))).trans
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hh) _)

theorem average_charge (h : Room d e b) (hp : 0 < p) :
    1/(b:ℝ)^(27*p) + 1/(b:ℝ)^(27*p) ≤ slack p * (1/(b:ℝ)^(22*p)) := by
  have hb : 2 ≤ (b:ℝ) := le_trans (by norm_num) h.real
  have h₀ := h.pos
  rw [slack,← add_div,one_add_one_eq_two,div_mul_div_comm,one_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc,← pow_succ']
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _)
    (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hb]) (by omega)

end LogRank.Frost

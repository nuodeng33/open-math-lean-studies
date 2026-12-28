module

public import LogRank.RoundRadius

/-! Comparing the coefficient budget with the fixed-degree inversion
constant and the cutoff for the scaled tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


def precision (b : ℕ) := (1:ℝ)/b^8
def factorSize (d : ℕ) : ℝ := 2^(10*d^3+30*d^2+10*d+27)

theorem b_one (hb : 2 ≤ b) : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
theorem b_pos (hb : 2 ≤ b) : 0 < (b:ℝ) := zero_lt_one.trans_le (b_one hb)
theorem p_small (hb : 2 ≤ b) : precision b ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (b_one hb)) (by have := b_pos hb; positivity)

theorem p_pos (hb : 2 ≤ b) : 0 < precision b := by
  have ht := b_pos hb
  unfold precision
  positivity

theorem tail_room (hb : 2 ≤ b) (hk : 0 < k) (hd : 2*k = d) (hc : d+d+1 ≤ b) :
    (↑(d+d):ℝ)+1 ≤ (precision b)^2 * (boost b k ^ (d+1))^2 := by
  have hp := b_pos hb
  have hR : boost b k ^ d = (b:ℝ)^18 := by
    rw [← hd,Nat.mul_comm,pow_mul,boost_power _ hk,← pow_mul]
  have hd' : boost b k ^ d ≤ boost b k ^ (d+1) :=
    pow_le_pow_right₀ (boost_ge hb _) (Nat.le_succ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (one_le_pow₀ (boost_ge hb _))) hd' 2) (sq_nonneg _))
  apply le_trans (by exact_mod_cast hc : (↑(d+d):ℝ)+1 ≤ b)
  rw [hR,precision]
  calc
    _ ≤ (b:ℝ)^20 := le_self_pow₀ (b_one hb) (by decide)
    _ = _ := by field_simp

theorem price_real {x : ℝ} (hb : 2 ≤ b) (h : x ≤ b) :
    x * precision b ≤ (1/(b:ℝ)^2)^2 := by
  have hp := b_pos hb
  apply le_trans (mul_le_mul_of_nonneg_right h (p_pos hb).le)
  rw [precision]
  field_simp
  exact one_le_pow₀ (b_one hb)

theorem lower_energy {x : ℝ} (hb : 2 ≤ b) (h : factorSize d ≤ b)
    (he : x^2 ≤ factorSize d * precision b) :
    x ≤ 1/(b:ℝ)^2 :=
  le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    (he.trans (price_real hb h))

theorem metric_charge {a u : ℝ} (hb : 2 ≤ b) (hc : a^2 * u ≤ b) :
    a^2 * (u / (↑(b^16):ℝ)^2) ≤ (precision b)^2 := by
  have hp := b_pos hb
  rw [← mul_div_assoc,Nat.cast_pow,precision]
  apply (div_le_div_of_nonneg_right hc (by positivity)).trans
  field_simp
  exact one_le_pow₀ (b_one hb)

theorem floor_scale {a : ℝ} (hb : 2 ≤ b) (hm : 10 ≤ m) (ha : |a| ≤ 2) :
    |a/(b:ℝ)^m| ≤ precision b := by
  have hp := b_pos hb
  rw [abs_div,abs_of_nonneg (pow_nonneg hp.le m),precision,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (ha.trans (by exact_mod_cast hb : (2:ℝ) ≤ b)) (by positivity))
  rw [← pow_succ']
  exact pow_le_pow_right₀ (b_one hb) (by omega)

end LogRank.Rounds

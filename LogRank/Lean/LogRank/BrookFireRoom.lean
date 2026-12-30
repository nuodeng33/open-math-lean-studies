module

public import LogRank.BrookFireBudget

/-! Sum the positive-degree series with a fixed absolute loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {d : ℕ} {L : ℝ}

theorem room (hd : 2 ≤ d) (hL : 4 ≤ L)
    (hpow : fireConstant*(d:ℝ)^3 ≤ L^32) :
    1 ≤ L/2^200 ∧ (d:ℝ) ≤ ((L/2^200)^2)^16 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  constructor
  · rw [one_le_div (by positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 32 ≠ 0) (by linarith only [hL] : 0 ≤ L)
    rw [← pow_mul]
    exact (le_mul_of_one_le_right fireConstant_pos.le (one_le_pow₀ hd')).trans hpow
  have hp : (d:ℝ) ≤ (d:ℝ)^3 :=
    by simpa only [pow_one] using pow_le_pow_right₀ hd' (show 1 ≤ 3 by decide)
  rw [← pow_mul,div_pow,← pow_mul,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left hp fireConstant_pos.le).trans hpow

theorem ratio_le (hL : 0 < L) (hs : 1 ≤ L/2^200) :
    64/L ≤ 1/2 := by
  have ht : (2:ℝ)^200 ≤ L := (one_le_div (by positivity)).mp hs
  have hu : (2:ℝ)^7 ≤ L :=
    (pow_le_pow_right₀ (by norm_num) (by decide : 7 ≤ 200)).trans ht
  rw [div_le_div_iff₀ hL (by norm_num)]
  linarith only [hu]

private theorem geometric_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (d : ℕ) :
    (∑ j ∈ range d, x^j) ≤ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ']
    simp only [pow_succ',pow_zero,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ih hx,hu]

theorem sum_fee (hL : 0 < L) (hs : 1 ≤ L/2^200) (d : ℕ) :
    (∑ j ∈ range d, 3*fee L (L/2^200) (j+1)) ≤ ((2:ℝ)^160)⁻¹ := by
  have h := geometric_bound (show 0 ≤ 64/L by positivity) (ratio_le hL hs) d
  simp only [fee,pow_succ' (64/L),← Finset.mul_sum]
  calc
    _ ≤ 3 * (64 * (L/2^200) * (64/L * 2)) := by gcongr
    _ = 24576 / 2^200 := by field_simp; ring
    _ ≤ _ := by norm_num

end Fire
end LogRank.Square.Fast.Brook

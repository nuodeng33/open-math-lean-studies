module

public import LogRank.BrookRatesTime

/-! A variable rate for the two weighted maxima. At a band endpoint the spectral cost still absorbs the full discount. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate


variable {δ η ξ t : ℝ} {m : ℕ}

def q (δ t : ℝ) : ℝ := exp (-(2-δ)*t)

theorem q_pos (δ t : ℝ) : 0 < q δ t := exp_pos _

theorem q_band (hδ : 0 ≤ δ) (i : ℕ) :
    1 ≤ ((16:ℝ)^i)^2 * q δ (bandTime i) := by
  rw [← exp_bandTime,q,← Real.exp_natCast_mul,← Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by
    push_cast
    linarith only [mul_nonneg hδ (bandTime_nonneg i)])

theorem q_weight (hm : 1 ≤ m) (t : ℝ) :
    q (1/m) t ^ m * exp t ^ (2*m-1) = 1 := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [q,← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,
      Nat.cast_sub (by omega : 1 ≤ 2*m)]
  push_cast
  rw [Real.exp_eq_one_iff]
  field_simp
  ring

theorem q_observation (hm : 1 ≤ m) (t : ℝ) (he : 0 < η) (hx : 0 ≤ ξ)
    (hb : η^(2*m-1) ≤ ξ^m) :
    1 ≤ ξ / q (1/m) t ∨ (exp t * η)^2 ≤ ξ / q (1/m) t := by
  have hp := q_pos (1/m) t
  have hs := q_weight hm t
  rcases le_total 1 (exp t * η) with h|h
  · left
    rw [le_div_iff₀ hp,one_mul]
    apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) hx
    have hu := one_le_pow₀ h (n := 2*m-1)
    rw [mul_pow] at hu
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ q (1/m) t ^ m) hu).trans
    rw [← mul_assoc,hs,one_mul]
    exact hb
  right
  rw [le_div_iff₀ hp]
  apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) hx
  rw [mul_pow,← pow_mul,show 2*m=(2*m-1)+1 by omega,pow_succ (exp t * η),
    mul_pow (exp t) η]
  calc
    _ = (q (1/m) t ^ m * exp t ^ (2*m-1)) * η^(2*m-1) * (exp t * η) := by ring
    _ ≤ ξ^m := by
      rw [hs,one_mul]
      exact (mul_le_of_le_one_right (by positivity) h).trans hb

end LogRank.Square.Fast.Brook.Rill

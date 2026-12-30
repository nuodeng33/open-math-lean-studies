module

public import LogRank.BrookFireBase

/-! One geometric rate suffices for all three branch estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {d : ℕ} {L s r B P E : ℝ}

def rate (d : ℕ) (L : ℝ) := 4 / ((d:ℝ)*L^2)

def fee (L s : ℝ) (h : ℕ) := 64*s*(64/L)^h

theorem rate_pos (hd : 0 < d) (hL : 0 < L) : 0 < rate d L := by
  unfold rate
  positivity

theorem fee_pos (hL : 0 < L) (hs : 0 < s) (h : ℕ) : 0 < fee L s h := by
  unfold fee
  positivity

theorem rate_le (hd : 0 < d) (hL : 0 < L) (hr : r ≤ 8) :
    64 * rate d L * r * (d:ℝ) ≤ (64/L)^2 := by
  rw [rate]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp
  linarith only [hr]

theorem budget (h : ℕ) (hd : 0 < d) (hL : 0 < L)
    (hr : 0 ≤ r) (hr' : r ≤ 8) (hb : 0 ≤ B) (hp : 0 ≤ P)
    (hm : B*P ≤ 4096*s^2 * E) :
    (((64:ℝ)^h * B) * (rate d L)^h) * (r^h * (d:ℝ)^h * P) ≤ (fee L s h)^2 * E := by
  have hR := rate_pos hd hL
  calc
    _ = (64 * rate d L * r * (d:ℝ))^h * (B*P) := by simp only [mul_pow]; ring
    _ ≤ ((64/L)^2)^h * (4096*s^2*E) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (rate_le hd hL hr') _) hm
        (mul_nonneg hb hp) (by positivity)
    _ = _ := by
      rw [fee,mul_pow (64*s),mul_pow (64:ℝ) s,← pow_mul, Nat.mul_comm 2 h,pow_mul]
      ring

end Fire
end LogRank.Square.Fast.Brook

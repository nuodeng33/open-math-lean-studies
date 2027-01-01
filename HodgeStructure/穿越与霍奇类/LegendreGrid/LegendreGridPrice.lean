import LegendreGridFactor
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Positivity

namespace LegendreGrid
open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem square_dvd {a b : ℤ} (h : a ∣ b) (hb : 0 < b) : a ^ 2 ≤ b ^ 2 := by
  have ht := Int.natAbs_le_of_dvd_ne_zero h hb.ne'
  have he : 0 ≤ (b + a) * (b - a) := mul_nonneg (by omega) (by omega)
  linarith

theorem odd_char (hp : 18 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

def expensive (p q : ℕ) : Prop :=
    ((p : ℤ) - 18) ^ p ≤
      2 ^ p * (((2 * (q : ℤ)) ^ 2 * 4 ^ (p-2)) * (1 + (p : ℤ))) ^ 2

theorem long_price (hp : 18 < p) {q : ℕ} (hq : 0 < q)
    (paidq : paid (ZMod p) (q : ℤ)) : expensive p q := by
  have hchar := odd_char hp
  have hd := upper_dvd (by omega) hchar paidq
  have hl := volume hchar (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hl
  apply le_trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply square_dvd _ (by positivity)
  exact mul_dvd_mul hd (dvd_refl _)

theorem determinant_test (hp : 18 < p) : (first (ZMod p)).det ≠ 0 :=
  regular (odd_char hp) (by rw [ZMod.card]; omega)

end LegendreGrid

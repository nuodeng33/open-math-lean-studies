import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace IE28

/-- The integer polynomial obtained by multiplying the eleven-site mark by
354375000. The coefficients are in ascending order. -/
def scaledMark (u : ℝ) : ℝ :=
    -291639931 * u ^ 1
     - 40426298 * u ^ 2
     - 50216320 * u ^ 3
     - 338226812 * u ^ 4
     + 18800815836 * u ^ 5
     - 743093592384 * u ^ 6
     + 15843854380508 * u ^ 7
     - 197732562039320 * u ^ 8
     + 1469056581475472 * u ^ 9
     - 6319592220608876 * u ^ 10
     + 14145516000000000 * u ^ 11

private noncomputable def lowerEndpoint : ℝ := 20369756797298 / 10^14
private noncomputable def upperEndpoint : ℝ := 20369756797299 / 10^14

theorem scaledMark_bounds {u : ℝ} (hu : 0 < u)
    (hn : (Nat.factorial 11 : ℝ) * u^11 = 1) :
    -(17 : ℝ) / 10^11 < scaledMark u / 354375000 ∧
      scaledMark u / 354375000 < -(16 : ℝ) / 10^11 := by
  have hl0 : 0 ≤ lowerEndpoint := by norm_num [lowerEndpoint]
  have hf : 0 < (Nat.factorial 11 : ℝ) := by norm_num [Nat.factorial]
  have hl : lowerEndpoint ≤ u := by
    by_contra! h
    have hpow := pow_le_pow_left₀ hu.le h.le 11
    have hcert : (Nat.factorial 11 : ℝ) * lowerEndpoint^11 < 1 := by
      norm_num [lowerEndpoint, Nat.factorial]
    have hbound := mul_le_mul_of_nonneg_left hpow hf.le
    rw [hn] at hbound
    exact (not_lt_of_ge hbound) hcert
  have hh : u ≤ upperEndpoint := by
    by_contra! h
    have hh0 : 0 ≤ upperEndpoint := by norm_num [upperEndpoint]
    have hpow := pow_le_pow_left₀ hh0 h.le 11
    have hcert : 1 < (Nat.factorial 11 : ℝ) * upperEndpoint^11 := by
      norm_num [upperEndpoint, Nat.factorial]
    have hbound := mul_le_mul_of_nonneg_left hpow hf.le
    rw [hn] at hbound
    exact (not_lt_of_ge hbound) hcert
  have hpowlo (n : ℕ) := pow_le_pow_left₀ hl0 hl n
  have hpowhi (n : ℕ) := pow_le_pow_left₀ hu.le hh n
  have hL : -(17 : ℝ) * 354375000 / 10^11 <
    -291639931 * upperEndpoint ^ 1
     - 40426298 * upperEndpoint ^ 2
     - 50216320 * upperEndpoint ^ 3
     - 338226812 * upperEndpoint ^ 4
     + 18800815836 * lowerEndpoint ^ 5
     - 743093592384 * upperEndpoint ^ 6
     + 15843854380508 * lowerEndpoint ^ 7
     - 197732562039320 * upperEndpoint ^ 8
     + 1469056581475472 * lowerEndpoint ^ 9
     - 6319592220608876 * upperEndpoint ^ 10
     + 14145516000000000 * lowerEndpoint ^ 11 := by
    norm_num [lowerEndpoint, upperEndpoint]
  have hU :
    -291639931 * lowerEndpoint ^ 1
     - 40426298 * lowerEndpoint ^ 2
     - 50216320 * lowerEndpoint ^ 3
     - 338226812 * lowerEndpoint ^ 4
     + 18800815836 * upperEndpoint ^ 5
     - 743093592384 * lowerEndpoint ^ 6
     + 15843854380508 * upperEndpoint ^ 7
     - 197732562039320 * lowerEndpoint ^ 8
     + 1469056581475472 * upperEndpoint ^ 9
     - 6319592220608876 * lowerEndpoint ^ 10
     + 14145516000000000 * upperEndpoint ^ 11
      < -(16 : ℝ) * 354375000 / 10^11 := by
    norm_num [lowerEndpoint, upperEndpoint]
  unfold scaledMark
  constructor
  · linarith only [hL, hpowhi 1, hpowhi 2, hpowhi 3, hpowhi 4, hpowlo 5, hpowhi 6, hpowlo 7, hpowhi 8, hpowlo 9, hpowhi 10, hpowlo 11]
  · linarith only [hU, hpowlo 1, hpowlo 2, hpowlo 3, hpowlo 4, hpowhi 5, hpowlo 6, hpowhi 7, hpowlo 8, hpowhi 9, hpowlo 10, hpowhi 11]

theorem scaledMark_neg {u : ℝ} (hu : 0 < u)
    (hn : (Nat.factorial 11 : ℝ) * u^11 = 1) : scaledMark u / 354375000 < 0 :=
  (scaledMark_bounds hu hn).2.trans (by norm_num)

end IE28

#print axioms IE28.scaledMark_bounds
#print axioms IE28.scaledMark_neg

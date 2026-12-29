import Mathlib.Tactic.LinearCombination
import BandEnergy

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def fluct (p : ι → ℝ) (v : ι → κ → ℝ) :=
  ∑ i, p i ^ 2 * square (v i - avg p v)

theorem fluctExpansion (p : ι → ℝ) (v : ι → κ → ℝ) :
    fluct p v = (∑ i, p i^2 * square (v i)) -
      2 * (∑ i, p i^2 * dot (v i) (avg p v)) +
      (∑ i, p i^2) * square (avg p v) := by
  unfold fluct
  rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [diffSq]
  ring

theorem variance {p : ι → ℝ} (v : ι → κ → ℝ) (hp : ∑ i, p i = 1)
    (hz : 0 < ∑ i, part p i) :
    (∑ i, part p i) * square (avg (weights p) v)
      = (∑ i, ∑ j, mass p i j * dot (v i) (v j))
        + (∑ i, part p i) * square (avg (weights p) v - avg p v) + fluct p v := by
  rw [rowSum, diffSq, fluctExpansion]
  have h := dotBalance v (avg p v) hp hz
  unfold square at *
  linear_combination 2 * h - dot (avg p v) (avg p v) * (totalBalance hp)

theorem fluct_nn (p : ι → ℝ) (v : ι → κ → ℝ) : 0 ≤ fluct p v :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (square_nn _)

theorem pairBound {p : ι → ℝ} {v : ι → κ → ℝ} {c : ℝ}
    (hb : ∀ i, 0 ≤ p i) (ha : ∀ i j, 0 < p i → 0 < p j → i ≠ j → c ≤ dot (v i) (v j)) :
    (∑ i, part p i) * c ≤ ∑ i, ∑ j, mass p i j * dot (v i) (v j) := by
  unfold part
  simp_rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases (hb i).eq_or_lt with ei|hi
  · simp [mass,←ei]
  rcases (hb j).eq_or_lt with ej|hj
  · simp [mass,←ej]
  by_cases h : i = j
  · simp [mass,h]
  exact mul_le_mul_of_nonneg_left (ha _ _ hi hj h) (mass_nn hb i j)

theorem quantitative {p : ι → ℝ} {v : ι → κ → ℝ} {c : ℝ}
    (hp : ∑ i, p i = 1) (hb : ∀ i, 0 ≤ p i)
    (hs : ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j)
    (ha : ∀ i j, 0 < p i → 0 < p j → i ≠ j → c ≤ dot (v i) (v j)) :
    (∑ i, part p i) * square (avg (weights p) v - avg p v) + fluct p v ≤
      (∑ i, part p i) * (square (avg (weights p) v) - c) := by
  rw [mul_sub, variance v hp (part_pos hb hs)]
  linarith only [pairBound hb ha]

end Band

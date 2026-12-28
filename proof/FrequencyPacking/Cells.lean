module

public import FrequencyPacking.Grid

@[expose] public section
namespace MultiplicationBudget.FrequencyPacking
open Finset MeasureTheory Set Filter
noncomputable section

variable {A B : Set ℝ} {a b L M : ℝ} {k j : ℕ} {U : Finset ℕ}

def cells (k : ℕ) : Finset ℕ := {k,k+1,k+2}

def cover (U : Finset ℕ) := U.biUnion cells

lemma in_cells : j ∈ cells k ↔ k ≤ j ∧ j ≤ k+2 := by simp [cells];omega

lemma cells_card (k : ℕ) : (cells k).card = 3 := by simp [cells]

lemma in_cover : j ∈ cover U ↔ ∃ k ∈ U, k ≤ j ∧ j ≤ k+2 := by
  simp only [cover,Finset.mem_biUnion,in_cells]

lemma length_anti (pos : 0 ≤ L) : Antitone (length L) := by
  intro i j le
  unfold length
  exact div_le_div_of_nonneg_left pos (by positivity)
    (pow_le_pow_right₀ (by norm_num) le)

lemma cell_exclusion {x y z : ℝ} {q : ℂ} (pos : 0 < M)
    (mem : k ≤ j ∧ j ≤ k+2)
    (lo : 2^k*M ≤ z) (hi : z < 2^(k+1)*M)
    (one : ‖phase (x*z)-q‖ ≤ 1/32) (two : ‖phase (y*z)-q‖ ≤ 1/32)
    (step : |x-y| ≤ length (1/M) (j+2)) :
    |x-y| ≤ length (1/M) (j+2+1) := by
  have zp : 0 < z := lt_of_lt_of_le (by positivity) lo
  have first := step.trans (length_anti (by positivity) (show k+2 ≤ j+2 by omega))
  have low : |x*z-y*z| ≤ 1/2 := by
    rw [←sub_mul,abs_mul,abs_of_pos zp]
    refine (mul_le_mul first hi.le zp.le (by unfold length;positivity)).trans ?_
    rw [length,pow_add,pow_succ (2:ℝ) k]
    field_simp
    norm_num
  have high := close low one two
  rw [←sub_mul,abs_mul,abs_of_pos zp] at high
  apply le_trans _ (length_anti (by positivity) (show j+2+1 ≤ k+5 by omega))
  rw [length,pow_add,div_div,le_div_iff₀ (by positivity)]
  linarith only [high,mul_le_mul_of_nonneg_left lo (abs_nonneg (x-y))]

end
end MultiplicationBudget.FrequencyPacking

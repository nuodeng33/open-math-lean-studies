module

public import LogRank.GroveTail

/-! Length and deletion budget with no ambient dimension in the estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


open LogRankConjecture
variable {f : X → Y → Bool} {y : Y → H → ℝ} {a d t u : ℕ}

def steps (d t : ℕ) := ⌈(t:ℝ)/log (d:ℝ)⌉₊

theorem steps_bounds (hd : 2 ≤ d) (ht : 0 < t) :
    0 < steps d t ∧ steps d t ≤ 2*t ∧
    (steps d t:ℝ) ≤ (t:ℝ)/log (d:ℝ) + 1 ∧ (2:ℝ)^t ≤ (d:ℝ)^(steps d t) := by
  have h₁ : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : (1:ℝ)/2 ≤ log (d:ℝ) :=
    le_trans (by linarith only [Real.log_two_gt_d9]) (log_le_log (by norm_num) h₁)
  have h₂ : 0 < log (d:ℝ) := by linarith
  have ht' : 0 < (t:ℝ) := by positivity
  have hl : (t:ℝ)/log (d:ℝ) ≤ steps d t := Nat.le_ceil _
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_,
    (Nat.ceil_lt_add_one (by positivity)).le,?_⟩
  · rw [div_le_iff₀ h₂,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hp ht'.le]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    exact (mul_le_of_le_one_right ht'.le
      (by linarith only [Real.log_two_lt_d9] : log 2 ≤ 1)).trans
      ((div_le_iff₀ h₂).mp hl)

theorem raw_loss (hm : m ≤ 2*t) :
    ((2^t:ℕ):ℝ) * ((m:ℝ) * ((U.card:ℝ) * exp (-5*t))) ≤
      U.card * (1/(2:ℝ)^t) := by
  have ht : (2:ℝ)^t ≤ exp (t:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow,log_exp]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith only [Real.log_two_lt_d9])
  have hh : (m:ℝ) ≤ exp (2*t) :=
    (show (m:ℝ) ≤ 2*t by exact_mod_cast hm).trans (by linarith only [Real.add_one_le_exp (2*(t:ℝ))])
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hz : (2:ℝ)^t * (m:ℝ) * exp (-5*t) ≤ 1/(2:ℝ)^t := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul ht hh (by positivity) (by positivity)) (exp_pos _).le)
      ht (by positivity) (by positivity)).trans
    rw [← exp_add, ← exp_add, ← exp_add,Real.exp_le_one_iff]
    linarith only [Nat.cast_nonneg (α := ℝ) t]
  exact (show (2:ℝ)^t * ((m:ℝ) * ((U.card:ℝ) * exp (-5*t))) = (U.card:ℝ) * (2^t * (m:ℝ) * exp (-5*t)) by ring).trans_le
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))

end LogRank.Grove

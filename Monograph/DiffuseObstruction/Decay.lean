module

public import DiffuseObstruction.Reserve

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open SecondTerm

variable {n h R j t r p K : ℕ} {γ C₀ C η : ℝ}

theorem Parameters.amplify (par : Parameters K h R j γ C₀ C η)
    (w : Window K h R j n t) :
    2*(saving h t:ℝ) ≤ (n:ℝ)^η := by
  have pos := w.npos
  have ph := w.scale.ph
  have pt := w.scale.cycle
  have le : ((1+12*h*t:ℕ):ℝ) ≤ T n*η := by
    have lo : (1:ℝ) ≤ (h:ℝ)*t := by exact_mod_cast (show 0 < h*t by positivity)
    have hi := mul_le_mul_of_nonneg_right par.strong
      (show 0 ≤ (h:ℝ)*t by positivity)
    have lb := mul_le_mul_of_nonneg_right w.low par.exponent.le
    push_cast
    linarith only [lo,hi,lb]
  have cmp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le
  rw [Real.rpow_natCast,pow_add,pow_one,Real.rpow_mul (by norm_num),T,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at cmp
  simpa only [saving,Nat.cast_pow,Nat.cast_ofNat] using cmp

theorem Parameters.tail (par : Parameters K h R j γ C₀ C η)
    (w : Window K h R j n t) :
    2*(n:ℝ)^(-(2+η)) ≤ atomBound n h t := by
  have pn := w.npos
  have good := save_pos h t
  have pos : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_neg pos.le,Real.rpow_add pos,Real.rpow_two,←div_eq_mul_inv,atomBound]
  field_simp
  linarith only [par.amplify w]

lemma Parameters.long (par : Parameters K h R j γ C₀ C η)
    (w : Window K h R j n t) :
    C*T n ≤ ((2^(j+layers t):ℕ):ℝ) := by
  have ht : (t:ℝ) ≤ 256*(2:ℝ)^layers t := by exact_mod_cast (layer_bounds w.size.time).2.le
  apply (mul_le_mul_of_nonneg_left w.high par.depth).trans
  rw [steps,Nat.cast_mul,←mul_assoc,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have step := mul_le_mul_of_nonneg_left ht
    (mul_nonneg par.depth (Nat.cast_nonneg (α := ℝ) (rate h)))
  have h₁ := mul_le_mul_of_nonneg_right par.length (show 0 ≤ (2:ℝ)^layers t by positivity)
  linarith only [step,h₁]

end
end MultiplicationBudget.DiffuseObstruction

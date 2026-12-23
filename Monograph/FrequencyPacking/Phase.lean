module

public import FrequencyPacking.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace MultiplicationBudget.FrequencyPacking
open Finset MeasureTheory Set Filter
noncomputable section

variable {A B : Set ℝ} {a b L M : ℝ} {k j : ℕ} {U : Finset ℕ}
open Real
open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2*π*x : ℝ):ℂ))

lemma continuous_phase : Continuous phase := by unfold phase;fun_prop

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_unit (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_mul_I]
  simp

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg,
    Complex.ofReal_neg,mul_neg,neg_mul]

lemma phase_re (x : ℝ) : (phase x).re = Real.cos (2*π*x) := by
  rw [phase,mul_comm,Complex.exp_ofReal_mul_I_re]

lemma chord (x : ℝ) (small : |x| ≤ 1/2) : 4*|x| ≤ ‖phase x-1‖ := by
  have pos := pi_pos
  have bound : |π*x| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pos]
    linarith only [mul_le_mul_of_nonneg_left small pos.le]
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*x/2 = π*x by ring,norm_mul]
  have leg := Real.mul_abs_le_abs_sin bound
  rw [abs_mul,abs_of_pos pos,←mul_assoc,div_mul_cancel₀ _ pos.ne'] at leg
  simpa using (show 4*|x| ≤ 2*|Real.sin (π*x)| by linarith only [leg])

lemma distance (x y : ℝ) : ‖phase (x-y)-1‖ = ‖phase x-phase y‖ := by
  calc
    _ = ‖(phase (x-y)-1)*phase y‖ := by rw [norm_mul,phase_unit,mul_one]
    _ = _ := by rw [sub_mul,←phase_add,sub_add_cancel,one_mul]

lemma close {x y : ℝ} {q : ℂ} (near : |x-y| ≤ 1/2)
    (left : ‖phase x-q‖ ≤ 1/32) (right : ‖phase y-q‖ ≤ 1/32) :
    |x-y| ≤ 1/64 := by
  have h := chord _ near
  rw [distance] at h
  have triangle := norm_sub_le (phase x-q) (phase y-q)
  rw [sub_sub_sub_cancel_right] at triangle
  linarith only [triangle,h,left,right]

end
end MultiplicationBudget.FrequencyPacking

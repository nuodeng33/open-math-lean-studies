module

public import WitnessCodes.Exponent

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open MeasureTheory
variable {β s e : ℝ} {h n : ℕ}

lemma margin (hs : 0 ≤ s)
    (room : 2*Real.logb 2 n ≤ (1-β)*h*s) (left : 4 ≤ β*h) (right : 8 ≤ β*s)
    (loss : e ≤ β/4*(h:ℝ)^2*s) :
    exponent n h s e ≤ -(β/4*(h:ℝ)^2*s) := by
  unfold exponent
  have hh : (0:ℝ) ≤ h := by positivity
  linarith only [loss,mul_le_mul_of_nonneg_left room hh,
    mul_le_mul_of_nonneg_right left (mul_nonneg hh hs),
    mul_le_mul_of_nonneg_right right (sq_nonneg (h:ℝ))]

theorem suppress {ι : Type} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : Set Ω} {Y : Ω → ι → ℤ} [Fintype ι]
    (bound : PatternBound μ G Y h (h^2) (saving n s) (2^e))
    (pos : 0 < n) (card : Fintype.card ι ≤ n) (hs : 0 ≤ s) (large : 3 ≤ h)
    (room : 2*Real.logb 2 n ≤ (1-β)*h*s) (left : 4 ≤ β*h) (right : 8 ≤ β*s)
    (loss : e ≤ β/4*(h:ℝ)^2*s) :
    μ.real {ω | ω ∈ G ∧ failure h (Y ω)} ≤ (2:ℝ)^(-s) := by
  refine (exponential_bound bound pos hs card large).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((margin hs room left right loss).trans ?_))
  have hh : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  linarith only [mul_le_mul_of_nonneg_right hh hs,
    mul_le_mul_of_nonneg_right left (show 0 ≤ (h:ℝ)*s by positivity)]

end
end MultiplicationBudget.WitnessCodes

module

public import StableProfiles.Main
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma integrable_cross (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (f₂ : Integrable (fun t => f t^2)) (g₂ : Integrable (fun t => g t^2)) :
    Integrable (fun t => f t*g t) :=
  ((memLp_two_iff_integrable_sq hf).mpr f₂).integrable_mul
    ((memLp_two_iff_integrable_sq hg).mpr g₂)

/-- A scaled integrated Young inequality. The small parameter is
already chosen as the square root of the relative error budget. -/
lemma young (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (f₂ : Integrable (fun t => f t^2)) (g₂ : Integrable (fun t => g t^2))
    (pa : 0 < a) (bf : (∫ t, f t^2) ≤ 3*b) (bg : (∫ t, g t^2) ≤ a^2*b) :
    (∫ t, f t*g t) ≤ 2*(a*b) := by
  have h : ∫ t, (2*a)*(f t*g t) ≤ ∫ t, a^2*(f t^2) + g t^2 := by
    apply integral_mono ((integrable_cross hf hg f₂ g₂).const_mul _) ((f₂.const_mul _).add g₂)
    intro t
    change 2*a*(f t*g t) ≤ a^2*(f t^2)+g t^2
    linarith only [sq_nonneg (a*f t-g t)]
  rw [integral_const_mul,integral_add (f₂.const_mul _) g₂,integral_const_mul] at h
  apply le_of_mul_le_mul_left _ pa
  linarith only [h,mul_le_mul_of_nonneg_left bf (sq_nonneg a),bg]

end
end MultiplicationBudget.CostFlatness

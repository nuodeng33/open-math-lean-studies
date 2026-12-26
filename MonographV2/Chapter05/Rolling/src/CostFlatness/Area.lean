module

public import CostFlatness.Original

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

namespace Test

variable {P : Sample} {A : Set ℝ} {K : ℝ} (h : Test P A K)
include h

lemma cap (t : ℝ) :
    A.indicator (fun _ => K^2) t ≤ restricted P A K t^2 + 2*K*P.field t := by
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht,restricted,Set.indicator_of_mem ht,sq_abs]
    linarith only [sq_nonneg (P.field t)]
  rw [Set.indicator_of_notMem ht]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) h.k_pos.le)
    (P.field_pos t))

lemma indicator_int : Integrable (A.indicator (fun _ => K^2)) := by
  apply (h.restricted_int.add (P.total_integral.const_mul (2*K))).mono'
    (aestronglyMeasurable_const.indicator h.measurable)
  apply Eventually.of_forall
  intro t
  have pos : 0 ≤ A.indicator (fun _ => K^2) t := by
    by_cases ht : t ∈ A <;> simp [ht,sq_nonneg]
  rw [Real.norm_eq_abs,abs_of_nonneg pos]
  exact h.cap _

lemma area_finite : volume A < ⊤ := by
  have hi := (integrable_indicator_iff h.measurable).mp h.indicator_int
  have ne := h.k_pos.ne'
  exact ((integrableOn_const_iff (by finiteness)).mp hi).resolve_left (by simp [ne])

lemma area : volume.real A ≤ 3*P.N/K := by
  have right := h.restricted_int.add (P.total_integral.const_mul (2*K))
  have le := integral_mono h.indicator_int right h.cap
  simp only [Pi.add_apply] at le
  rw [integral_indicator h.measurable,setIntegral_const,smul_eq_mul,
    integral_add h.restricted_int (P.total_integral.const_mul _),integral_const_mul,P.mass] at le
  have hh := h.flat
  have err := hh.error_bound.trans (mul_le_of_le_one_left hh.room
    (pow_le_one₀ hh.positive.le hh.small))
  apply (le_div_iff₀ h.k_pos).mpr
  apply le_of_mul_le_mul_right _ h.k_pos
  linarith only [le,err]

end Test

end
end MultiplicationBudget.CostFlatness

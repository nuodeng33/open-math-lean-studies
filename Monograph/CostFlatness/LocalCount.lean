module

public import CostFlatness.Window

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

variable (P : Sample)

lemma local_count (i : ℕ) :
    (P.Q i:ℝ) ≤ ∫ t, P.field t * box (P.g i) t := by
  have good (j : ℕ) (_ : j ∈ P.s) : Integrable (fun t => (P.g j).ρ t * box (P.g i) t) :=
    (P.g j).density.product _ (box_int _)
  unfold Sample.field Sample.Q
  simp_rw [sum_mul]
  rw [integral_finsetSum _ good,←sum_boole]
  apply sum_le_sum
  intro j _
  split
  next close =>
    have eq := box_contains (P.g i) (P.g j) close
    simp only [eq,(P.g j).unit,le_refl]
  exact integral_nonneg fun t => mul_nonneg ((P.g j).bounds t).1 (box_pos ..)

namespace Flat

variable {P} {K u : ℝ} {e : ℝ → ℝ} (h : Flat P K u e)
include h

lemma box_error (i : ℕ) : Integrable (fun t => e t * box (P.g i) t) :=
  integrable_cross h.measurable (box_int _).aestronglyMeasurable h.square (box_sq _)

lemma Q_error (i : ℕ) :
    (P.Q i:ℝ) ≤ 6*K + ∫ t, e t * box (P.g i) t := by
  have hf := integrable_cross P.total_integral.aestronglyMeasurable
    (box_int (P.g i)).aestronglyMeasurable P.field_sq (box_sq _)
  have bound : ∫ t, P.field t * box (P.g i) t ≤
      ∫ t, K * box (P.g i) t + e t * box (P.g i) t := by
    apply integral_mono_ae hf (((box_int _).const_mul _).add (h.box_error i))
    filter_upwards [h.upper] with t ht
    change P.field t * box (P.g i) t ≤ K * box (P.g i) t + e t * box (P.g i) t
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right ht (box_pos ..)
  rw [integral_add ((box_int _).const_mul _) (h.box_error i),integral_const_mul,
    box_mass,mul_comm K] at bound
  exact (local_count P i).trans bound

lemma translated (v : ℝ) : Integrable (fun t => P.field (t+v) * e t) :=
  integrable_cross (P.total_integral.comp_add_right v).aestronglyMeasurable
    h.measurable (P.field_sq.comp_add_right v) h.square

lemma shift_error (v : ℝ) : (∫ t, P.field (t+v) * e t) ≤ 2*tol P K u := by
  apply young (P.total_integral.comp_add_right v).aestronglyMeasurable
    h.measurable (P.field_sq.comp_add_right v) h.square h.positive _ h.error_bound
  rw [integral_add_right_eq_self (μ := volume) (fun t => P.field t^2) v]
  exact h.control

end Flat

end
end MultiplicationBudget.CostFlatness

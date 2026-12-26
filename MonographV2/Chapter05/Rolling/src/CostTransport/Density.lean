module

public import CostTransport.Share

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

variable (P : Sample) {i : ℕ}

lemma row_measurable (p : Row) : Measurable p.ρ := by
  have hb (a b : ℝ) : Measurable (band a b) := measurable_const.indicator measurableSet_Ioc
  rw [p.middle]
  exact ((hb ..).add (hb ..)).div_const _

lemma field_measurable : Measurable P.field :=
  Finset.measurable_fun_sum _ fun _ _ => row_measurable _

lemma share_measurable (i : ℕ) : Measurable (fun t => share P t i) :=
  (measurable_const.mul (row_measurable _)).div (field_measurable P)

lemma start_measurable (i : ℕ) : Measurable (start P i) :=
  Finset.measurable_fun_sum _ fun j _ => share_measurable P j

lemma stop_measurable (i : ℕ) : Measurable (stop P i) :=
  (start_measurable P i).add (share_measurable P i)

lemma density_measurable (i : ℕ) : Measurable (density P i) := by
  let A : Set (ℝ × ℝ) := {p | start P i p.1 < p.2 ∧ p.2 ≤ stop P i p.1}
  have ha : MeasurableSet A := (measurableSet_lt
    ((start_measurable P i).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((stop_measurable P i).comp measurable_fst))
  have eq : density P i = fun p => P.field p.1/2 * A.indicator (fun _ => (1:ℝ)) p := by
    funext x
    simp only [density,band,Set.indicator,A,Set.mem_Ioc,Set.mem_ofPred_eq]
  rw [eq]
  exact (((field_measurable P).comp measurable_fst).div_const _).mul
    (measurable_const.indicator ha)

abbrev plane : Measure (ℝ × ℝ) := volume.prod volume

lemma density_int (hi : i ∈ P.s) : Integrable (density P i) plane := by
  apply ((P.total_integral.div_const 2).mul_prod (band_integrable 0 2)).mono'
    (density_measurable P i).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg P i z)]
    exact density_le P hi z.1 z.2

lemma density_mass (hi : i ∈ P.s) : (∫ z, density P i z ∂plane) = 1 := by
  rw [integral_prod _ (density_int P hi)]
  simp_rw [integral_slice P hi,(P.g i).unit]

end
end MultiplicationBudget.CostTransport

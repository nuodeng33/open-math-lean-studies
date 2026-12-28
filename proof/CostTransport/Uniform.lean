module

public import CostTransport.Column

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

variable (P : Sample)

def segment := Set.Ioc (0:ℝ) 2

lemma finite_segment : volume segment < ⊤ := by
  rw [segment,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

lemma band_measure (A : Set ℝ) :
    (∫ v in A, band 0 2 v) = volume.real (A ∩ segment) := by
  rw [band,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,Measure.restrict_apply measurableSet_Ioc,Set.inter_comm,segment,measureReal_def]

lemma sheet_second (A : Set ℝ) (ha : MeasurableSet A) :
    ∑ i ∈ P.s, sheet P i (Prod.snd ⁻¹' A) = ENNReal.ofReal (P.N/2)*volume (A ∩ segment) := by
  let f := fun z : ℝ × ℝ => P.field z.1/2 * band 0 2 z.2
  have pos : 0 ≤ᵐ[plane.restrict (Prod.snd ⁻¹' A)] f := Eventually.of_forall fun z =>
    mul_nonneg (div_nonneg (P.field_pos _) (by norm_num)) (band_bounds ..).1
  have id (z : ℝ × ℝ) : ∑ i ∈ P.s, ENNReal.ofReal (density P i z) = ENNReal.ofReal (f z) := by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => density_nonneg ..)]
    exact congrArg ENNReal.ofReal (density_sum P z.1 z.2)
  have it : Integrable f plane := (P.total_integral.div_const 2).mul_prod (band_integrable ..)
  have set : (Prod.snd ⁻¹' A : Set (ℝ × ℝ)) = Set.univ ×ˢ A := by ext; simp
  have val : (∫ z in Prod.snd ⁻¹' A, f z ∂plane) = P.N/2*volume.real (A ∩ segment) := by
    rw [set,setIntegral_prod_mul (fun t => P.field t/2) (band 0 2) Set.univ A,
      setIntegral_univ,integral_div,P.mass,band_measure]
  have small : volume (A ∩ segment) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) finite_segment).ne
  simp only [sheet,withDensity_apply _ (measurable_snd ha)]
  rw [←lintegral_finsetSum (f := fun i z => ENNReal.ofReal (density P i z))
    _ (fun i _ => (density_measurable P i).ennreal_ofReal)]
  simp_rw [id]
  rw [←ofReal_integral_eq_lintegral_ofReal it.integrableOn pos,val,
    ENNReal.ofReal_mul (div_nonneg (n_nonneg P) (by norm_num)),measureReal_def,
    ENNReal.ofReal_toReal small]

end
end MultiplicationBudget.CostTransport

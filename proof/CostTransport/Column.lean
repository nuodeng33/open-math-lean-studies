module

public import CostTransport.Bill
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

/-- The auxiliary measure keeps the log position t as well as
the point v in the target interval. -/
def sheet (P : Sample) (i : ℕ) :=
  plane.withDensity (fun p => ENNReal.ofReal (density P i p))

def column (P : Sample) (K : ℝ) (i : ℕ) :=
  (sheet P i).map (fun p => (P.c i/K,p.2))

def gap (p : ℝ × ℝ) := |p.2-p.1|

variable (P : Sample) {i : ℕ}

lemma sheet_mass (hi : i ∈ P.s) : sheet P i Set.univ = 1 := by
  rw [sheet,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal (density_int P hi)
      (Eventually.of_forall (density_nonneg P i)),density_mass P hi,ENNReal.ofReal_one]

lemma send (K : ℝ) (i : ℕ) : Measurable (fun p : ℝ × ℝ => (P.c i/K,p.2)) :=
  measurable_const.prodMk measurable_snd

lemma column_fst (hi : i ∈ P.s) (K : ℝ) :
    (column P K i).map Prod.fst = Measure.dirac (P.c i/K) := by
  rw [column,Measure.map_map measurable_fst (send P K i)]
  change (sheet P i).map (fun _ => P.c i/K) = _
  rw [Measure.map_const,sheet_mass P hi,one_smul]

lemma column_snd (i : ℕ) (K : ℝ) :
    (column P K i).map Prod.snd = (sheet P i).map Prod.snd := by
  rw [column,Measure.map_map measurable_snd (send P K i)]
  rfl

lemma gap_measurable : Measurable gap := by
  unfold gap
  simp_rw [←Real.norm_eq_abs]
  exact (measurable_snd.sub measurable_fst).norm

lemma column_int (hi : i ∈ P.s) (K : ℝ) : Integrable gap (column P K i) := by
  rw [column,integrable_map_measure gap_measurable.aestronglyMeasurable
    (send P K i).aemeasurable,sheet,integrable_withDensity_iff_integrable_smul₀'
      (density_measurable P i).ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg ..),smul_eq_mul]
  exact bill_int P hi K

lemma column_cost (i : ℕ) (K : ℝ) :
    (∫ p, gap p ∂column P K i) = ∫ p, bill P K i p ∂plane := by
  rw [column,integral_map (send P K i).aemeasurable gap_measurable.aestronglyMeasurable,
    sheet,integral_withDensity_eq_integral_toReal_smul (density_measurable P i).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg ..),smul_eq_mul]
  rfl

end
end MultiplicationBudget.CostTransport

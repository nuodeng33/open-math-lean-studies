import ParityHistProjected
import ParityChartC3History
/-! p is the ordinary Lebesgue area of all ideal survivors, not a
candidate measurable ParityChart.density chosen after the comparison. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

open MAIS.CoinLine.ParityChart

def idealArea (D : Dynamics ι) (P : Guard ι) (s : ℝ) :=
  volume.real (Prod.mk s ⁻¹' forever D P 0)

theorem slice_in_box (D : Dynamics ι) (P : Guard ι) (s : ℝ) :
    Prod.mk s ⁻¹' forever D P 0 ⊆ D.box := by
  intro y hy
  obtain ⟨w,hw,_⟩ := Set.mem_iInter.mp (show (s,y) ∈ forever D P 0 from hy) 0
  exact (hw 0).2.2

theorem idealArea_eq (D : Dynamics ι) (P : Guard ι) (s : ℝ) :
    ENNReal.ofReal (idealArea D P s) = volume (Prod.mk s ⁻¹' forever D P 0) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top D.compact.measure_lt_top.ne
    (measure_mono (slice_in_box D P s)))

theorem idealArea_m (M : BorelData D P) : Measurable (idealArea D P) :=
  (measurable_measure_prodMk_left (ν:=(volume : Measure Plane)) (forever_m M 0)).ennreal_toReal

theorem idealArea_proj (M : BorelData D P) :
    projected Prod.fst (forever D P 0) = ParityChart.density volume (idealArea D P) := by
  ext1 X hm
  rw [projected,Measure.map_apply measurable_fst hm,Measure.restrict_apply (measurable_fst hm),
    Measure.volume_eq_prod, Measure.prod_apply ((measurable_fst hm).inter (forever_m M 0)),
    ParityChart.density,withDensity_apply _ hm,←lintegral_indicator hm]
  exact lintegral_congr fun s => by
    by_cases hs : s ∈ X
    · rw [Set.indicator_of_mem hs,idealArea_eq]
      congr 1
      ext y
      simp [hs]
    · rw [Set.indicator_of_notMem hs]
      have hh : Prod.mk s ⁻¹' (Prod.fst ⁻¹' X ∩ forever D P 0) = ∅ := by
        ext y; simp [hs]
      rw [hh,measure_empty]

theorem projected_cut {f : Base → ℝ} (S : Set Base) (hf : Measurable f)
    (hu : MeasurableSet U) :
    projected f (S ∩ f ⁻¹' U) = (projected f S).restrict U := by
  rw [projected,projected,Measure.restrict_map hf hu,
    Measure.restrict_restrict (hf hu), Set.inter_comm]

theorem density_cut (p : ℝ → ℝ) (hu : MeasurableSet U) (ht : U ⊆ T) :
    ParityChart.density (volume.restrict T) (U.indicator p) = ParityChart.density (volume.restrict U) p := by
  have h : (fun s => ENNReal.ofReal (U.indicator p s)) =
      U.indicator (fun s => ENNReal.ofReal (p s)) := by
    funext s
    by_cases hs : s ∈ U <;> simp [hs]
  rw [ParityChart.density,ParityChart.density,h,withDensity_indicator hu,Measure.restrict_restrict_of_subset ht]

theorem idealArea_cut (M : BorelData D P) (hu : MeasurableSet U) (ht : U ⊆ T) :
    projected Prod.fst (forever D P 0 ∩ Prod.fst ⁻¹' U) =
      ParityChart.density (volume.restrict T) (U.indicator (idealArea D P)) := by
  rw [projected_cut _ measurable_fst hu,idealArea_proj M,
    density_cut _ hu ht,ParityChart.density,ParityChart.density,restrict_withDensity hu]

end MAIS.CoinLine.Parity.History


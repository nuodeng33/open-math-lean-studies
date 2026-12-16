import ParityChartPhysical
/-! # Fubini along physical radius and measured terminal label (Appendix C.3 interface). -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def fiber (E : Set Box) (r : ℝ) : Set Hidden3 := {x | (r,x) ∈ E}

theorem fiber_m {E : Set Box} (hm : MeasurableSet E) (r : ℝ) : MeasurableSet (fiber E r) :=
  hm.preimage (measurable_const.prodMk measurable_id)

theorem polar_sections {E : Set Box} (hEm : MeasurableSet E) {R : ℝ}
    (hE : ∀ x ∈ E, x.1 ∈ Ioo 0 R) {τ : Box → ℝ} (hτ : Measurable τ)
    {m : ℝ → Measure ℝ} (hmap : ∀ r ∈ Ioo 0 R,
      Measure.map (fun z => τ (r,z)) (volume.restrict (fiber E r)) = m r)
    {W : ℝ × ℝ → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ x in E, W (x.1,τ x)) = ∫⁻ r in Ioo 0 R, ∫⁻ s, W (r,s) ∂m r := by
  have hW1 : Measurable (fun x : Box => W (x.1,τ x)) :=
    hW.comp (measurable_fst.prodMk hτ)
  rw [←lintegral_indicator hEm]
  change (∫⁻ x, E.indicator (fun x : Box => W (x.1,τ x)) x ∂((volume : Measure ℝ).prod (volume : Measure Hidden3))) = _
  rw [lintegral_prod _ (hW1.indicator hEm).aemeasurable,←lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioo 0 R
  · have hf : Measurable (fun s : ℝ => W (r,s)) := hW.comp (measurable_const.prodMk measurable_id)
    have ht : Measurable (fun y : Hidden3 => τ (r,y)) := hτ.comp (measurable_const.prodMk measurable_id)
    rw [Set.indicator_of_mem hr, ←hmap r hr,lintegral_map hf ht,
      ←lintegral_indicator (fiber_m hEm r)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ fiber E r
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (show (r,y) ∈ E from hy)]
    · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem (show (r,y) ∉ E from hy)]
  · rw [Set.indicator_of_notMem hr]
    have hz (y : Hidden3) : (r,y) ∉ E := fun hx => hr (hE _ hx)
    simp only [Set.indicator_of_notMem (hz _),lintegral_zero]

theorem C3_density {ν : Measure ℝ} {p : ℝ→ℝ} {pR : ℝ→ℝ→ℝ} (hp : Measurable p) (r : ℝ)
    (hr : Measurable (fun s => ParityGaussian.ratio p pR s r))
    (h : ∀ᵐ s ∂ν, 0 ≤ p s ∧ (p s = 0 → pR s r = 0)) :
    (ParityGaussian.baseMeasure ν p).withDensity (fun s => ENNReal.ofReal (ParityGaussian.ratio p pR s r)) =
      ν.withDensity (fun s => ENNReal.ofReal (pR s r)) := by
  let f := fun s => ENNReal.ofReal (p s)
  let k := fun s => ENNReal.ofReal (ParityGaussian.ratio p pR s r)
  change (ν.withDensity f).withDensity k = _
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hp
  have hk : Measurable k := ENNReal.measurable_ofReal.comp hr
  rw [←withDensity_mul ν hf hk]
  apply withDensity_congr_ae
  filter_upwards [h] with s hs
  change ENNReal.ofReal (p s) * ENNReal.ofReal (ParityGaussian.ratio p pR s r) = _
  rw [←ENNReal.ofReal_mul hs.1]
  congr 1
  unfold ParityGaussian.ratio
  split_ifs with he
  · simp [he,hs.2 he]
  · field_simp

#print axioms polar_sections
#print axioms C3_density


end MAIS.CoinLine.ParityChart

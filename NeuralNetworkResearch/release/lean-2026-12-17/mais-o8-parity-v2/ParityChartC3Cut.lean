import ParityChartC3Actual
/-! # A terminal cut on a larger chart commutes with the C.3 density statement. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem push_terminal_cut {r η : ℝ} {D : Set Hidden3} {I : Set ℝ} (hI : MeasurableSet I)
    {b : OrthonormalBasis (Fin 3) ℝ E3} :
    Measure.map (fun z => terminalCoord η b (r,z))
      (volume.restrict (D ∩ (fun z => terminalCoord η b (r,z)) ⁻¹' I)) =
      (Measure.map (fun z => terminalCoord η b (r,z)) (volume.restrict D)).restrict I := by
  have hm : Measurable (fun z : Hidden3 => terminalCoord η b (r,z)) :=
    (terminalCoord_m η b).comp (measurable_const.prodMk measurable_id)
  rw [Measure.restrict_map hm hI,Measure.restrict_restrict (hm hI),inter_comm]

theorem entryDensity_restrict_terminal {ν : Measure ℝ} {p : ℝ→ℝ} {η δ R C : ℝ}
    {I : Set ℝ} (hI : MeasurableSet I) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hOuter : ∀ r ∈ Ioo 0 R, ∃ (D : Set Hidden3) (q : ℝ→ℝ),
      fiber (entryCoords η δ R b) r = D ∩ (fun z => terminalCoord η b (r,z)) ⁻¹' I ∧
      Measure.map (fun z => terminalCoord η b (r,z)) (volume.restrict D) = density ν q ∧
      ∀ᵐ s ∂ν, 0 ≤ p s ∧ 0 ≤ q s ∧ |q s-p s| ≤ C*r*p s) :
    EntryDensity η δ R C b (ν.restrict I) p := by
  intro r hr
  obtain ⟨D,q,hD,hq,h⟩ := hOuter r hr
  refine ⟨q,?_,ae_restrict_of_ae h⟩
  rw [hD,push_terminal_cut hI,hq,density,restrict_withDensity hI]

theorem terminal_in_halfopen {η δ R : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {x : Box}
    (hx : x ∈ entryCoords η δ R b) : terminalCoord η b x ∈ Ioc sLo sHi := by
  have h : initial η b x ∈ Entry η δ R := hx
  let s := endpoint η (initial η b x)
  have hs : 0 < s := h.1.1
  have hl : Qlo < qRay s := h.1.2.1
  have hu : qRay s ≤ Qhi := h.1.2.2.1
  have hh := compact_arc hs hl.le hu
  change sLo < s ∧ s ≤ sHi
  refine ⟨?_,hh.2⟩
  unfold sLo
  apply (Real.sqrt_lt' hs).mpr
  rw [div_lt_iff₀ constants.1]
  unfold qRay at hl
  linarith only [hl]

#print axioms entryDensity_restrict_terminal
#print axioms terminal_in_halfopen


end MAIS.CoinLine.ParityChart

import ParityChartActualBound
import ParityChartC3History
/-! # The actual finite-time longitudinal marginals converge to the C.3 entry marginal. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def finiteLong (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (n : ℕ) (x : Box) :=
  (unchart η b (unpack (Z η (2*n) (initial η b x)))).2.1

theorem finiteLong_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (n : ℕ) :
    Measurable (finiteLong η b n) :=
  (measurable_fst.comp measurable_snd).comp ((unchart_m η b).comp
    (unpack.measurable.comp ((zm η (2*n)).comp (initial_m η b))))

theorem finiteLong_tendsto {η d δ R : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {x : Box} (hx : x ∈ entryCoords η δ R b) :
    Tendsto (fun n : ℕ => finiteLong η b n x) atTop (𝓝 (terminalCoord η b x)) :=
  entry_longitudinal_tendsto hη hg hb (S:=initial η b x) hx

def actualSlice (η δ R : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (r : ℝ) : Measure ℝ :=
  Measure.map (fun z => terminalCoord η b (r,z)) (volume.restrict (fiber (entryCoords η δ R b) r))

def actualHistorySlice (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (r : ℝ)
    (D : ℕ→Set Hidden3) (n : ℕ) : Measure ℝ :=
  Measure.map (fun z => finiteLong η b n (r,z)) (volume.restrict (D n))

theorem actual_history_weak {η d δ R r : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {D : ℕ → Set Hidden3} (hD : ∀ n, MeasurableSet (D n)) (hDec : Antitone D)
    (hT : (volume : Measure Hidden3) (D 0) < ∞)
    (hEx : (⋂ n, D n) = fiber (entryCoords η δ R b) r) :
    WeakTests (actualHistorySlice η b r D) (actualSlice η δ R b r) := by
  let μ := (volume : Measure Hidden3).restrict (D 0)
  haveI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Hidden3).restrict (D 0)) univ < ∞
    rw [Measure.restrict_apply_univ]; exact hT⟩
  have hfm (n : ℕ) : Measurable (fun z : Hidden3 => finiteLong η b n (r,z)) :=
    (finiteLong_m η b n).comp (measurable_const.prodMk measurable_id)
  have htm : Measurable (fun z : Hidden3 => terminalCoord η b (r,z)) :=
    (terminalCoord_m η b).comp (measurable_const.prodMk measurable_id)
  have hlim (z : Hidden3) (hz : z ∈ ⋂ n, D n) :
      Tendsto (fun n : ℕ => finiteLong η b n (r,z)) atTop (𝓝 (terminalCoord η b (r,z))) := by
    rw [hEx] at hz
    exact finiteLong_tendsto hη hg hb (show (r,z) ∈ entryCoords η δ R b from hz)
  have hh := weak_tests_survival (μ:=μ) hD hDec hfm htm hlim
  have hR (n : ℕ) : μ.restrict (D n) = volume.restrict (D n) :=
    Measure.restrict_restrict_of_subset (hDec (Nat.zero_le n))
  have hR' : μ.restrict (⋂ n, D n) = volume.restrict (⋂ n, D n) :=
    Measure.restrict_restrict_of_subset (iInter_subset D 0)
  simp_rw [hR,hR',hEx] at hh
  exact hh

#print axioms actual_history_weak

theorem entryDensity_of_history_bounds {η d δ R C κ g : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℝ→ℝ} (hp : Measurable p)
    [IsFiniteMeasure (density ν p)]
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hκ' : κ < 1) (hgap0 : 0 < g)
    (hgap : ∀ᵐ s ∂ν, p s = 0 ∨ g ≤ p s)
    (hgeom : ∀ r ∈ Ioo 0 R, ∃ (D : ℕ→Set Hidden3) (ι : ℕ→Measure ℝ),
      (∀ n, MeasurableSet (D n)) ∧ Antitone D ∧ (volume : Measure Hidden3) (D 0) < ∞ ∧
      (⋂ n, D n) = fiber (entryCoords η δ R b) r ∧ WeakTests ι (density ν p) ∧
      (∀ᶠ n in atTop, actualHistorySlice η b r D n ≤ ι n + ENNReal.ofReal (C*r) • ν ∧
        ι n ≤ actualHistorySlice η b r D n + ENNReal.ofReal (C*r) • ν) ∧
      (∀ J, ∃ K : ℝ≥0, ∀ᶠ n in atTop, actualHistorySlice η b r D n ≤
        (K:ℝ≥0∞) • ι (n-J) + ENNReal.ofReal ((C*r)*κ^J) • ν)) :
    EntryDensity η δ R (C/g) b ν p := by
  intro r hr
  obtain ⟨D,ι,hD,hd',hD0,hEx,hi,habs,hRare⟩ := hgeom r hr
  have hweak := actual_history_weak hη hg hb hD hd' hD0 hEx
  have hmbr : fiber (entryCoords η δ R b) r ⊆ D 0 := by
    rw [←hEx]
    exact iInter_subset _ _
  haveI : IsFiniteMeasure (actualSlice η δ R b r) := by
    constructor
    unfold actualSlice
    have htm : Measurable (fun z : Hidden3 => terminalCoord η b (r,z)) :=
      (terminalCoord_m η b).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply htm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact (measure_mono hmbr).trans_lt hD0
  obtain ⟨q,_,hq,ha⟩ := relative_density_from_histories hp (mul_nonneg hC hr.1.le)
    hgap0 hκ hκ' hgap hweak hi habs hRare
  refine ⟨q,hq,?_⟩
  simpa only [mul_div_right_comm] using ha

#print axioms entryDensity_of_history_bounds

end MAIS.CoinLine.ParityChart

import ParityChartNegativeProfile
import ParityChartPlus11
import ParityEntry
/-! # The chart and terminal projection of the original Borel entry event. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def entryCoords (η δ R : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) : Set Box :=
  initial η b ⁻¹' Entry η δ R

def terminalCoord (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (x : Box) :=
  endpoint η (initial η b x)

theorem initial_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    Measurable (initial η b) :=
  unpack.symm.measurable.comp ((rot b).measurable.comp (scale_m ..))

theorem entryCoords_m (η δ R : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    MeasurableSet (entryCoords η δ R b) :=
  (Entry_m η δ R).preimage (initial_m η b)

theorem terminalCoord_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    Measurable (terminalCoord η b) := (endpoint_m η).comp (initial_m η b)

theorem entryCoords_band {η δ R : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {x : Box} (hx : x ∈ entryCoords η δ R b) : x.1 ∈ Ioo 0 R := by
  have h : initial η b x ∈ Entry η δ R := hx
  exact ⟨by rw [←initial_amp η b x];exact h.2.1,
    by rw [←initial_amp η b x];exact h.2.2.1⟩

theorem entryCoords_local {η d δ R : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hg : Guarded η d δ) {x : Box} (hx : x ∈ entryCoords η δ R b) :
    0 < terminalCoord η b x ∧
      VisibleEnd η (initial η b x) (terminal η (terminalCoord η b x)) ∧
      localized d 1 η (fun n => Z η n (initial η b x)) (terminal η (terminalCoord η b x)) := by
  have h := entry_spec hg (S:=initial η b x) (R:=R) hx
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem chart_unchart {η : ℝ} (hη : 0 < η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    {x : Box} (hx : 0 < x.1) : chart η b (unchart η b x) = x := by
  change rot b (scale (longScale η) (sideScale η)
    (unscale (longScale η) (sideScale η) ((rot b).symm x))) = x
  rw [scale_inv (long_pos hη) (side_pos hη) (show (rot b).symm x ∈ positive from hx),
    MeasurableEquiv.apply_symm_apply]

theorem into_entry_coords {η d δ R : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {S : State}
    (ht : Trace η S) (ha : a S < 0) (ha' : a (Z η 1 S) < R) (hc : closeTo η δ S) :
    ∃ x ∈ entryCoords η δ R b, unpack (Z η 1 S) = chart η b x ∧
      terminalCoord η b x = endpoint η S ∧ x.1 = a (Z η 1 S) := by
  obtain ⟨hE,hT⟩ := into_entry hη hg ht ha ha' hc
  let x := unchart η b (unpack (Z η 1 S))
  have h : chart η b x = unpack (Z η 1 S) := chart_unchart hη b hE.2.1
  have h1 : initial η b x = Z η 1 S := by
    unfold initial
    rw [h, MeasurableEquiv.symm_apply_apply]
  have h2 : x.1 = a (Z η 1 S) := by rw [←initial_amp η b x,h1]
  exact ⟨x,by change initial η b x ∈ Entry η δ R; rw [h1]; exact hE,h.symm,by unfold terminalCoord;rw [h1,hT],h2⟩

#print axioms into_entry_coords


end MAIS.CoinLine.ParityChart

import ParityChartEntry
import ParityChartRayTube
import ParityNegEntry
/-! # The actual localized negative entry event, with one common upper-coordinate envelope. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def sLo := √((1+Qlo)/Kval)
def sHi := √((1+Qhi)/Kval)
def letter := pattern Length827Bridge.full

theorem qBounds : 0 < Qlo ∧ 0 < Qhi ∧ Qhi < 1 := by norm_num [Qlo,Qhi]

theorem compact_arc {s : ℝ} (hs : 0 < s) (hl : Qlo ≤ qRay s) (hu : qRay s ≤ Qhi) :
    s ∈ Icc sLo sHi := by
  have hk := constants.1
  have hls := qBounds.1
  have hus := qBounds.2.1
  refine ⟨(sqrt_le_left hs.le).mpr ?_,(le_sqrt hs.le (by positivity)).mpr ?_⟩
  · rw [div_le_iff₀ hk]
    unfold qRay at hl
    linarith only [hl]
  · rw [le_div_iff₀ hk]
    unfold qRay at hu
    linarith only [hu]

theorem compact_arc_lo {s : ℝ} (h : s ∈ Icc sLo sHi) : 0 < s ∧ Qlo ≤ qRay s := by
  have hk := constants.1
  have hls := qBounds.1
  have hp : 0 < sLo := by unfold sLo; positivity
  have hs := hp.trans_le h.1
  refine ⟨hs,?_⟩
  have hh := (sqrt_le_left hs.le).mp h.1
  rw [div_le_iff₀ hk] at hh
  unfold qRay
  linarith only [hh]

theorem frozen_state_det {η : ℝ} {M : Finset Site} (S : State) :
    (Frozen.D η M S).det = (fderiv ℝ (frozen4 η M) (coords 1 S)).det := by
  rw [frozen4_deriv,ContinuousLinearEquiv.symm_apply_apply]
  exact (LinearMap.det_conj (Frozen.D η M S).toLinearMap (coords 1).toLinearEquiv).symm

theorem local_negative_actual {η d δ : ℝ} (hη : 0 < η) (hd : 0 < d) (hd' : d < 1)
    (hg : Guarded η d δ) :
    ∃ ε > 0, ∀ (R β : ℝ), 0 < β →
    ∀ (A : Set State) (hAm : MeasurableSet A) (b : OrthonormalBasis (Fin 3) ℝ E3),
    (∀ S ∈ A, Trace η S ∧ a S < 0 ∧ a (Z η 1 S) < R ∧ closeTo η δ S ∧
      distSq (terminal η (endpoint η S)) S < ε) →
    ENNReal.ofReal (mass A β) ≤
      ∫⁻ x in entryCoords η δ R b, ENNReal.ofReal (chartConstant η*x.1^2) *
        ENNReal.ofReal (negProfile η d β (terminalCoord η b) x) := by
  obtain ⟨γ,hγ,hγinj,hγdet⟩ := frozen9_on_ray (qlo:=Qlo) (slo:=sLo) (shi:=sHi)
    hη qBounds.1 (by norm_num [Qlo]) hd
    (fun _ h => compact_arc_lo h) Length827Bridge.full
  refine ⟨γ^2,sq_pos_of_pos hγ,?_⟩
  intro R β hβ A hAm b hA
  let E := entryCoords η δ R b
  let τ := terminalCoord η b
  have hE : E ⊆ positive := fun _ hx => (entryCoords_band hx).1
  have hclose (S : State) (hS : S ∈ A) :
      endpoint η S ∈ Icc sLo sHi ∧ dist (coords 1 S) (lineEnd η (endpoint η S)) < γ := by
    obtain ⟨htr,_,_,_,hcl⟩ := hA S hS
    refine ⟨compact_arc htr.1 htr.2.1.le htr.2.2.1,?_⟩
    apply (sq_lt_sq₀ (dist_nonneg) hγ.le).mp
    rwa [lineEnd_dist_sq]
  have hM : ∀ S ∈ A, live L (u S) = letter := by
    intro S hS
    obtain ⟨htr,ha,_,hc,_⟩ := hA S hS
    exact (hg S htr hc).2.2.1 0 ha
  have hinj : InjOn (Frozen.F η letter) A := by
    intro S hS T hT hh
    have hdom (X : State) (hx : X ∈ A) :
        coords 1 X ∈ Metric.thickening γ (lineEnd η '' Icc sLo sHi) :=
      Metric.mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ (hclose X hx).1,(hclose X hx).2⟩
    apply (coords 1).injective
    apply hγinj (hdom S hS) (hdom T hT)
    change coords 1 (Frozen.F η (pattern Length827Bridge.full) ((coords 1).symm (coords 1 S))) =
      coords 1 (Frozen.F η (pattern Length827Bridge.full) ((coords 1).symm (coords 1 T)))
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (coords 1) hh
  refine negative_chart_weight hη hd hd' hβ b hAm hM hinj hE (entryCoords_m η δ R b) (terminalCoord_m η b) ?_
  intro S hS
  obtain ⟨ht,ha,ha',hc,_⟩ := hA S hS
  obtain ⟨x,hx,he,hτ,hamp⟩ := into_entry_coords hη hg b ht ha ha' hc
  refine ⟨x,hx,he,?_⟩
  change 0 < qRay (terminalCoord η b x) ∧ qRay (terminalCoord η b x) < 1 ∧
    x.1 ≤ (1+d)*qRay (terminalCoord η b x)*|a S| ∧
    (1-d)*ParityGaussian.D (qRay (terminalCoord η b x))*(a S)^2 ≤
      energy (unpack S)-tRay η (terminalCoord η b x) ∧
    (1-d)*qRay (terminalCoord η b x) ≤ |(Frozen.D η letter S).det|
  rw [hτ,hamp]
  refine ⟨qBounds.1.trans ht.2.1,ht.2.2.1.trans_lt qBounds.2.2,?_,?_,?_⟩
  · have hw := (hg S ht hc).2.1.2.1.2.2
    rw [(terminal_spec hη ht.1).2.2.1] at hw
    have hw' : |a (Z η 1 S)| / |a S| ≤ (1+d)*qRay (endpoint η S) := hw
    exact (le_abs_self _).trans ((div_le_iff₀ (abs_pos.mpr ha.ne)).mp hw')
  · have hw := (hg S ht hc).2.1.2.1.1
    rw [(terminal_spec hη ht.1).2.2.1,(terminal_spec hη ht.1).2.2.2.1] at hw
    exact hw
  · rw [frozen_state_det]
    exact hγdet (endpoint η S) (hclose S hS).1 S (hclose S hS).2

#print axioms local_negative_actual

theorem negative_entry_actual {η d δ : ℝ} (hη : 0 < η) (hd : 0 < d) (hd' : d < 1)
    (hg : Guarded η d δ) :
    ∃ ε > 0, ∀ (R β : ℝ), 0 < β → ∀ b : OrthonormalBasis (Fin 3) ℝ E3,
    ENNReal.ofReal (mass (NegEntry η δ R ε) β) ≤
      ∫⁻ x in entryCoords η δ R b, ENNReal.ofReal (chartConstant η*x.1^2) *
        ENNReal.ofReal (negProfile η d β (terminalCoord η b) x) := by
  obtain ⟨ε,hε,h⟩ := local_negative_actual hη hd hd' hg
  exact ⟨ε,hε,fun R β hβ b => h R β hβ (NegEntry η δ R ε) (NegEntry_m η δ R ε) b
    (fun _ hS => hS)⟩

#print axioms negative_entry_actual

end MAIS.CoinLine.ParityChart

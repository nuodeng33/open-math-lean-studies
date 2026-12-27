import SevenPhysicalPrefixEvent
import SevenAnchorReadoutLaw
import SevenQMixtureMeasurable
import SevenQSignLaw
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2200000

/-- Failure event on the literal normalized pair (row42, other 36 rows),
with the original c=Y42/22 and actual gamma/Delta fixed. -/
def originalPrefixBadPair (n k:ℕ) (γ Δ:ℝ) : Set (ℝ×(Fin 36→ℝ)) :=
  {p | p.2 ∉ actualFinPrefixGood n k (p.1/22) γ Δ}

theorem originalPrefixBadPair_measurable (n k:ℕ) (γ Δ:ℝ) :
    MeasurableSet (originalPrefixBadPair n k γ Δ) := by
  unfold originalPrefixBadPair actualFinPrefixGood
  by_cases h:extra n k=true
  · simp only [h,ite_true]
    let g:ℝ×(Fin 36→ℝ)→(ℝ×ℝ×ℝ)×DescPrefix 36 :=
      fun p=>((p.1/22,γ,Δ),(descEquiv 36).symm p.2)
    have hg:Measurable g :=
      ((measurable_fst.div_const _).prodMk (measurable_const.prodMk measurable_const)).prodMk
        ((descEquiv 36).symm.measurable.comp measurable_snd)
    exact (hg (actualPrefixGood_joint_measurable n k 36)).compl
  · have h':extra n k=false:=Bool.eq_false_of_not_eq_true h
    simp [h']

/-- Exact probability of this jointly measurable physical failure
under the row42 law and the remaining mixed coefficient measure.
This consumes the genuine original finite prefix event, not a count. -/
theorem originalPrefixBadPair_mass (n k:ℕ) (γ Δ:ℝ) (a:Option ℕ)
    (ν:Measure ℝ) :
    ((ν.prod (Measure.pi fun i:Fin 36=>descMixedLaw a i.val))
      (originalPrefixBadPair n k γ Δ)).toReal =
      ∫ q,1-actualCellMass n k (q/22) γ Δ a ∂ν := by
  let μ:=Measure.pi fun i:Fin 36=>descMixedLaw a i.val
  let S:=originalPrefixBadPair n k γ Δ
  have hS:MeasurableSet S:=originalPrefixBadPair_measurable n k γ Δ
  have he:∀q:ℝ,(Prod.mk q) ⁻¹' S=(actualFinPrefixGood n k (q/22) γ Δ)ᶜ := by
    intro q
    rfl
  have hm:Measurable (fun q:ℝ=>μ ((Prod.mk q) ⁻¹' S)) :=
    measurable_measure_prodMk_left (ν:=μ) hS
  have hfinite : ∀ᵐ q ∂ν, μ ((Prod.mk q) ⁻¹' S)<∞ := by
    filter_upwards with q
    rw [he]
    change (Measure.pi fun i:Fin 36=>descMixedLaw a i.val) (actualFinPrefixGood n k (q/22) γ Δ)ᶜ < _
    rw [actualPhysicalPrefix_bad_mass]
    exact ENNReal.ofReal_lt_top
  change ((ν.prod μ) S).toReal = _
  rw [Measure.prod_apply hS,←integral_toReal hm.aemeasurable hfinite]
  apply integral_congr_ae
  filter_upwards with q
  rw [he]
  change ((Measure.pi fun i:Fin 36=>descMixedLaw a i.val) (actualFinPrefixGood n k (q/22) γ Δ)ᶜ).toReal=_
  rw [actualPhysicalPrefix_bad_mass,ENNReal.toReal_ofReal (sub_nonneg.mpr (actualCellMass_range n k (q/22) γ Δ a).2)]

/-- The actual normalized 37-coordinate bad event is the pullback of the
actual pair event by the original row42 splitting equivalence. -/
def originalPrefixBad37 (n k:ℕ) (γ Δ:ℝ) : Set (Fin 37→ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 37=>ℝ) 0) ⁻¹' originalPrefixBadPair n k γ Δ

theorem originalPrefixBad37_non42 (n k:ℕ) (γ Δ:ℝ) (i:Fin 36) :
    ((Measure.pi (originalAnchorLaw i.succ)) (originalPrefixBad37 n k γ Δ)).toReal =
      ∫ q, 1-actualCellMass n k (q/22) γ Δ (some i.val) ∂unitLaw := by
  unfold originalPrefixBad37
  rw [(originalAnchorSplit0_non42 i).measure_preimage (originalPrefixBadPair_measurable n k γ Δ).nullMeasurableSet]
  exact originalPrefixBadPair_mass n k γ Δ (some i.val) unitLaw

theorem originalPrefixBad37_row42 (n k:ℕ) (γ Δ:ℝ) :
    ((Measure.pi (originalAnchorLaw 0)) (originalPrefixBad37 n k γ Δ)).toReal =
      ∫ q, 1-actualCellMass n k (q/22) γ Δ none ∂signLaw := by
  have hp:=MeasurePreserving.symm originalJoin originalJoin_law
  have he:cubeLaw (Fin 36)=Measure.pi (fun i:Fin 36=>descMixedLaw none i.val) := by
    rfl
  unfold originalPrefixBad37
  change ((Measure.pi (originalAnchorLaw 0)) (originalJoin.symm ⁻¹' originalPrefixBadPair n k γ Δ)).toReal = _
  rw [hp.measure_preimage (originalPrefixBadPair_measurable n k γ Δ).nullMeasurableSet,he]
  exact originalPrefixBadPair_mass n k γ Δ none signLaw

#print axioms originalPrefixBadPair_measurable
#print axioms originalPrefixBadPair_mass
#print axioms originalPrefixBad37_non42
#print axioms originalPrefixBad37_row42
end
end ChapterSixVolume

import MAISO51Sign
import MAISO51Candidates

/-! # O51: from the original mixed optimizer to the stationary chart -/

open MeasureTheory Set
open scoped Topology
open MAIS.PhaseSymmetry MAIS.O51Global MAIS.O51Moments MAIS.O51Candidates

namespace MAIS.O51Phase

noncomputable section

private theorem coordinate_ae_unit (S : ℝ) :
    ∀ᵐ x ∂AlignmentFrontier.coordinateLaw S, x ∈ Icc (0 : ℝ) 1 := by
  rw [AlignmentFrontier.coordinateLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _⟩

private theorem rowRisk_dead {S a g b : ℝ}
    (ha : 0 ≤ a) (hg : g ≤ 0) (hb : b ≤ -a) :
    rowRisk S a g b = targetMoment S := by
  change (∫ p : ℝ × ℝ, (relu (a * p.1 + g * p.2 + b) - p.1) ^ 2 ∂featureLaw S) =
    ∫ p : ℝ × ℝ, p.1 ^ 2 ∂featureLaw S
  have h : ∀ᵐ p ∂featureLaw S, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    filter_upwards [coordinate_ae_unit S] with x hx
    filter_upwards [coordinate_ae_unit S] with y hy
    exact ⟨hx, hy⟩
  apply integral_congr_ae
  filter_upwards [h] with p hp
  have h₁ := mul_le_mul_of_nonneg_left hp.1.2 ha
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hg hp.2.1
  have hpre : a * p.1 + g * p.2 + b ≤ 0 := by linarith
  simp [relu, max_eq_left hpre]

private theorem rowRisk_nonneg (S a g b : ℝ) : 0 ≤ rowRisk S a g b :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem live_chart_of_competitive {S I penalty s : ℝ} {x : MixedChart}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 ≤ penalty) (hs : 0 < s)
    (hx : 0 < x.1)
    (he : objective S I penalty (Real.sqrt s) (-x.1 * Real.sqrt s) (s * x.2.1)
      (s * x.1 * x.2.2) ≤ min 1 I * variance S) :
    -1 < x.2.1 ∧ -x.1 < x.2.2 := by
  set t := x.1
  have hq : 0 < 1 - S := sub_pos.mpr hS'
  have hv : 0 ≤ variance S := by
    unfold variance
    exact div_nonneg (mul_nonneg hq.le (by linarith)) (by norm_num)
  have hgap : variance S < targetMoment S := by
    rw [targetMoment_eq hS.le hS'.le]
    unfold variance
    nlinarith [sq_pos_of_pos hq]
  have hb₁ := (mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv).trans_lt
    (by simpa using hgap)
  have hb₂ := (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) I) hv).trans_lt
    (mul_lt_mul_of_pos_left hgap hI)
  have hsq := Real.sq_sqrt hs.le
  have hdiag : (-t * Real.sqrt s) ^ 2 = s * t ^ 2 := by
    rw [mul_pow, hsq]
    ring
  have hcross : Real.sqrt s * (-t * Real.sqrt s) = -(s * t) := by
    calc
      _ = -((Real.sqrt s) ^ 2 * t) := by ring
      _ = _ := by rw [hsq]
  change 0 < t at hx
  change objective S I penalty (Real.sqrt s) (-t * Real.sqrt s) (s * x.2.1)
    (s * t * x.2.2) ≤ min 1 I * variance S at he
  unfold objective at he
  rw [hsq, hdiag, hcross] at he
  have hn : -(s * t) ≤ 0 := neg_nonpos.mpr (mul_nonneg hs.le hx.le)
  have hR : 0 ≤ 2 * penalty * (-(s * t)) ^ 2 := by positivity
  constructor
  · by_contra! hdead
    rw [rowRisk_dead hs.le hn (by nlinarith [mul_le_mul_of_nonneg_left hdead hs.le])] at he
    have hother := mul_nonneg hI.le (rowRisk_nonneg S (s * t ^ 2) (-(s * t)) (s * t * x.2.2))
    linarith
  · by_contra! hdead
    have hb : s * t * x.2.2 ≤ -(s * t ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hdead (mul_nonneg hs.le hx.le)
      nlinarith only [hmul]
    rw [rowRisk_dead (by positivity : 0 ≤ s * t ^ 2) hn hb] at he
    linarith [rowRisk_nonneg S s (-(s * t)) (s * x.2.1)]

/-- Every mixed global optimizer of the original model gives a maximizing
physical gain with a positive tilt and two live rows. -/
theorem mixed_global_has_live_chart {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ x : MixedChart, 0 < x.1 ∧ -1 < x.2.1 ∧ -x.1 < x.2.2 ∧
      IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x := by
  have hsign := MAIS.O51Sign.mixed_global_negative_cross hS hS' hI hp hw₁ hw₂ hmin
  obtain ⟨s, hs, x, hx, he, hr⟩ :=
    opposite_globalMinimizer_has_minimizing_ray hS.le hS'.le hsign hmin
  have hpures := pure_objectives hS.le hS'.le I penalty
  have hle₁ := (hmin 1 0 0 ((1 - S) / 2)).trans_eq hpures.1
  have hle₂ := (hmin 0 1 ((1 - S) / 2) 0).trans_eq hpures.2
  have hv : 0 ≤ variance S := by
    unfold variance
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hS'.le) (by linarith)) (by norm_num)
  have hbound : objective S I penalty w₁ w₂ b₁ b₂ ≤ min 1 I * variance S := by
    by_cases hI' : I ≤ 1
    · simpa [min_eq_right hI'] using hle₁
    · simpa [min_eq_left (le_of_not_ge hI')] using hle₂
  have he' := (objective_opposite_chart hS.le hS'.le hs.le I penalty x hx.le).trans he.symm
  obtain ⟨h, k⟩ := live_chart_of_competitive hS hS' hI hp.le hs hx (he'.trans_le hbound)
  exact ⟨x, hx, h, k, maximizing_mixedGain_of_ray_min hI.le hp hx hr⟩

/-- Every original mixed global minimizer appears in the paper's guarded
stationary equations for one of the 32 polynomial chambers. -/
theorem mixed_global_has_polynomial_candidate {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ (x : MixedChart) (large : Bool) (j l : Fin 4),
      (∀ i, 0 ≤ o51ClippingGuard large j l x i) ∧
      IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x ∧
      StationaryRatio
        (fun y => (paperChamberP S I large j l y) ^ 2)
        (fun y => 24 * y.1 * (paperChamberQ S I large j l y + 48 * penalty * y.1 ^ 3))
        x (mixedGain S I penalty x) := by
  obtain ⟨x, hx, hh, hk, hm⟩ := mixed_global_has_live_chart hS hS' hI hp hw₁ hw₂ hmin
  obtain ⟨large, j, l, hc⟩ := o51_clippingChamber_covers hx hh hk
  let U : Set MixedChart := {y | 0 < y.1}
  let V : Set MixedChart := {y | ∀ i, 0 < o51ClippingGuard large j l y i}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hV : IsOpen V := o51_clippingChamber_isOpen large j l
  have hxU : x ∈ U := hx
  have hxV : x ∈ closure V := o51_clippingChamber_mem_closure hc
  have hlocal : IsLocalMax (mixedGain S I penalty) x :=
    Filter.mem_of_superset (hU.mem_nhds hxU) hm
  have hN := ((paperChamberP_contDiff S I large j l).pow 2).contDiffOn (s := U)
  have hpolyQ := paperChamberQ_contDiff S I large j l
  have hpolyD : ContDiff ℝ 1 (fun y : MixedChart =>
      24 * y.1 * (paperChamberQ S I large j l y + 48 * penalty * y.1 ^ 3)) := by
    fun_prop
  have hD := hpolyD.contDiffOn (s := U)
  have hbranch := (paperChamber_branch_agreement (K := (1 : ℝ))
    hS.le hS'.le hI.le hp zero_lt_one large j l).1
  have hQ := (paperChamberPQ_eq S I hc).2.trans (paperPQ_eq hS.le hS'.le I x hx).2
  have hden : 0 < 24 * x.1 * (paperChamberQ S I large j l x + 48 * penalty * x.1 ^ 3) := by
    have hfactor : 0 < 24 * x.1 := mul_pos (by norm_num) hx
    calc
      0 < (24 * x.1) ^ 2 * (mixedPrediction S I x + penalty * mixedInterference x) :=
        mul_pos (sq_pos_of_pos hfactor) (mixed_denominator_pos hI.le hp hx)
      _ = _ := by rw [hQ]; unfold mixedInterference; ring
  refine ⟨x, large, j, l, hc, hm, ?_⟩
  exact stationaryRatio_of_localMax_on_chamberClosure hU hV hxU hxV
    (mixedGain_contDiffOn hS.le hS'.le hI.le hp) hN hD hbranch hden hlocal

end

#print axioms MAIS.O51Phase.mixed_global_has_live_chart
#print axioms MAIS.O51Phase.mixed_global_has_polynomial_candidate

end MAIS.O51Phase

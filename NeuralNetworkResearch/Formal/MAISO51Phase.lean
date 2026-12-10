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
theorem mixed_global_has_profiled_chart {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ x : MixedChart, 0 < x.1 ∧ -1 < x.2.1 ∧ -x.1 < x.2.2 ∧
      IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x ∧
      0 < mixedCross S I x ∧
      objective S I penalty w₁ w₂ b₁ b₂ =
        (1 + I) * ((1 - S) / 3) - mixedGain S I penalty x := by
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
  let C := (1 + I) * ((1 - S) / 3)
  let B := min 1 I * variance S
  have hq : 0 < 1 - S := sub_pos.mpr hS'
  have hvar : variance S < (1 - S) / 3 := by
    unfold variance
    nlinarith [sq_pos_of_pos hq]
  have hbC : B < C := by
    calc
      B ≤ variance S := by
        simpa [B] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv
      _ < (1 - S) / 3 := hvar
      _ ≤ C := by dsimp [C]; nlinarith [mul_nonneg hI.le hq.le]
  have hD := mixed_denominator_pos (S := S) hI.le hp hx
  have hcompetitive : rayEnergy C (mixedCross S I x) (mixedPrediction S I x)
      (mixedInterference x) penalty s ≤ C - (C - B) := by
    rw [sub_sub_cancel]
    exact he.symm.trans_le hbound
  have hM : 0 < mixedCross S I x :=
    crossMoment_pos_of_competitive_scale (sub_pos.mpr hbC) hs hD hcompetitive
  have hscale := (positive_scale_min_iff hM hD).mp (fun u hu => hr x hx u hu.le)
  have hval : objective S I penalty w₁ w₂ b₁ b₂ = C - mixedGain S I penalty x := by
    rw [he, hscale, rayEnergy_at_profiledScale hD]
    rfl
  exact ⟨x, hx, h, k, maximizing_mixedGain_of_ray_min hI.le hp hx hr, hM, hval⟩

/-- Every mixed global optimizer of the original model gives a maximizing
physical gain with a positive tilt and two live rows. -/
theorem mixed_global_has_live_chart {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ x : MixedChart, 0 < x.1 ∧ -1 < x.2.1 ∧ -x.1 < x.2.2 ∧
      IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x := by
  obtain ⟨x, hx, hh, hk, hm, _, _⟩ := mixed_global_has_profiled_chart hS hS' hI hp hw₁ hw₂ hmin
  exact ⟨x, hx, hh, hk, hm⟩

/-- Every original mixed global minimizer appears in the paper's guarded
stationary equations for one of the 32 polynomial chambers. -/
theorem mixed_global_has_profiled_polynomial_candidate {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ (x : MixedChart) (large : Bool) (j l : Fin 4),
      (∀ i, 0 ≤ o51ClippingGuard large j l x i) ∧
      IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x ∧
      StationaryRatio
        (fun y => (paperChamberP S I large j l y) ^ 2)
        (fun y => 24 * y.1 * (paperChamberQ S I large j l y + 48 * penalty * y.1 ^ 3))
        x (mixedGain S I penalty x) ∧
      0 < mixedCross S I x ∧
      objective S I penalty w₁ w₂ b₁ b₂ =
        (1 + I) * ((1 - S) / 3) - mixedGain S I penalty x := by
  obtain ⟨x, hx, hh, hk, hm, hM, he⟩ := mixed_global_has_profiled_chart hS hS' hI hp hw₁ hw₂ hmin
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
  refine ⟨x, large, j, l, hc, hm, ?_, hM, he⟩
  exact stationaryRatio_of_localMax_on_chamberClosure hU hV hxU hxV
    (mixedGain_contDiffOn hS.le hS'.le hI.le hp) hN hD hbranch hden hlocal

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
  obtain ⟨x, large, j, l, hg, hm, hs, _, _⟩ :=
    mixed_global_has_profiled_polynomial_candidate hS hS' hI hp hw₁ hw₂ hmin
  exact ⟨x, large, j, l, hg, hm, hs⟩

/-- The baseline gain plus all the feasible stationary mixed gains of (8). -/
def paperGainCandidates (S I penalty K : ℝ) : Set ℝ :=
  insert K {z | ∃ (x : MixedChart) (large : Bool) (j l : Fin 4),
    (∀ i, 0 ≤ o51ClippingGuard large j l x i) ∧ 0 < x.1 ∧
    0 < mixedCross S I x ∧ K ≤ z ∧
    StationaryRatio
      (fun y => (paperChamberP S I large j l y) ^ 2)
      (fun y => 24 * y.1 * (paperChamberQ S I large j l y + 48 * penalty * y.1 ^ 3))
      x z}

private theorem paperCandidate_objective {S I penalty : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hI : 0 ≤ I) (hp : 0 < penalty)
    {x : MixedChart} {large : Bool} {j l : Fin 4} {z : ℝ}
    (hg : ∀ i, 0 ≤ o51ClippingGuard large j l x i) (ht : 0 < x.1)
    (hM : 0 < mixedCross S I x)
    (hs : StationaryRatio
      (fun y => (paperChamberP S I large j l y) ^ 2)
      (fun y => 24 * y.1 * (paperChamberQ S I large j l y + 48 * penalty * y.1 ^ 3)) x z) :
    ∃ (u : ℝ), 0 < u ∧
      objective S I penalty (Real.sqrt u) (-x.1 * Real.sqrt u) (u * x.2.1) (u * x.1 * x.2.2) =
        (1 + I) * ((1 - S) / 3) - z := by
  let C := (1 + I) * ((1 - S) / 3)
  have hden := mixed_denominator_pos (S := S) hI hp ht
  have hPQ := paperPQ_eq hS hS' I x ht
  obtain ⟨hP, hQ⟩ := paperChamberPQ_eq S I hg
  have hP' := hP.trans hPQ.1
  have hQ' := hQ.trans hPQ.2
  have hz : z = mixedGain S I penalty x := by
    rcases hs with ⟨hB, he, _⟩
    have hr := (rational_selector_identities (mixedCross S I x) (mixedPrediction S I x)
      1 x.1 penalty zero_lt_one ht).1
    have hform : mixedGain S I penalty x =
        (paperChamberP S I large j l x) ^ 2 /
          (24 * x.1 * (paperChamberQ S I large j l x + 48 * penalty * x.1 ^ 3)) := by
      rw [hP', hQ']
      exact hr.symm
    dsimp only at hB he
    rw [hform, he]
    exact (mul_div_cancel_right₀ z hB.ne').symm
  let u := mixedCross S I x / (mixedPrediction S I x + penalty * mixedInterference x)
  have hu : 0 < u := div_pos hM hden
  refine ⟨u, hu, ?_⟩
  rw [objective_opposite_chart hS hS' hu.le I penalty x ht.le, hz]
  exact rayEnergy_at_profiledScale hden

/-- The guarded stationary comparison has the correct greatest value for the
original objective whenever its minimum is attained. The attainment premise
is the physical one, and feasible candidates use actual mixed networks. -/
theorem paperGainCandidates_isGreatest_of_global {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    let C := (1 + I) * ((1 - S) / 3)
    let K := C - min 1 I * variance S
    IsGreatest (paperGainCandidates S I penalty K) (C - objective S I penalty w₁ w₂ b₁ b₂) := by
  dsimp only
  let C := (1 + I) * ((1 - S) / 3)
  let B := min 1 I * variance S
  let K := C - B
  let f := objective S I penalty w₁ w₂ b₁ b₂
  have hv : 0 ≤ variance S := by
    unfold variance
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hS'.le) (by linarith)) (by norm_num)
  have hpures := pure_objectives hS.le hS'.le I penalty
  have hle : f ≤ B := by
    by_cases hb : I ≤ 1
    · simpa [B, min_eq_right hb] using (hmin 1 0 0 ((1 - S) / 2)).trans_eq hpures.1
    · simpa [B, min_eq_left (le_of_not_ge hb)] using (hmin 0 1 ((1 - S) / 2) 0).trans_eq hpures.2
  change IsGreatest (paperGainCandidates S I penalty K) (C - f)
  constructor
  · by_cases hzero : w₁ = 0 ∨ w₂ = 0
    · have he := le_antisymm hle (lower_bound_pure_objective hS.le hS'.le hI.le
        penalty w₁ w₂ b₁ b₂ hzero)
      have hk : C - f = K := by rw [he]
      rw [hk]
      exact Set.mem_insert _ _
    · obtain ⟨x, large, j, l, hg, hm, hs, hM, he⟩ :=
        mixed_global_has_profiled_polynomial_candidate hS hS' hI hp
          (fun h => hzero (Or.inl h)) (fun h => hzero (Or.inr h)) hmin
      have ht : 0 < x.1 := by
        have hD := hs.1
        have h0 := hg (0 : Fin 8)
        change 0 ≤ x.1 at h0
        by_contra! h
        have hz : x.1 = 0 := le_antisymm h h0
        simp [hz] at hD
      have hf : C - f = mixedGain S I penalty x := by
        change f = C - mixedGain S I penalty x at he
        linarith
      rw [hf]
      refine Set.mem_insert_of_mem _ ⟨x, large, j, l, hg, ht, hM, ?_, hs⟩
      rw [← hf]
      exact sub_le_sub_left hle _
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨x, large, j, l, hg, ht, hM, _, hs⟩
    · exact sub_le_sub_left hle _
    · obtain ⟨u, _, he⟩ := paperCandidate_objective hS.le hS'.le hI.le hp hg ht hM hs
      have hcomp := (hmin (Real.sqrt u) (-x.1 * Real.sqrt u) (u * x.2.1)
        (u * x.1 * x.2.2)).trans_eq he
      change f ≤ C - z at hcomp
      linarith

/-- On the original sparse-uniform parameter range, the pure gain is positive. -/
theorem pure_gain_pos {S I : ℝ} (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) :
    0 < (1 + I) * ((1 - S) / 3) - min 1 I * variance S := by
  have hq : 0 < 1 - S := sub_pos.mpr hS'
  have hv : 0 ≤ variance S := by
    unfold variance
    exact div_nonneg (mul_nonneg hq.le (by linarith)) (by norm_num)
  have hbound := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv
  have hvar : variance S < (1 - S) / 3 := by
    unfold variance
    nlinarith [sq_pos_of_pos hq]
  have hC : (1 - S) / 3 ≤ (1 + I) * ((1 - S) / 3) := by
    nlinarith [mul_nonneg hI.le hq.le]
  linarith

/-- Every mixed global optimizer tied with pure at a positive penalty yields
a guarded root of the paper's cutoff system (14), with the penalty as its value. -/
theorem mixed_global_pure_tie_has_cutoff_candidate {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂)
    (htie : objective S I penalty w₁ w₂ b₁ b₂ = min 1 I * variance S) :
    let K := (1 + I) * ((1 - S) / 3) - min 1 I * variance S
    ∃ (x : MixedChart) (large : Bool) (j l : Fin 4),
      (∀ i, 0 ≤ o51ClippingGuard large j l x i) ∧
      0 < x.1 ∧ 0 < mixedCross S I x ∧
      StationaryRatio
        (fun y => (paperChamberP S I large j l y) ^ 2 - 24 * K * y.1 *
          paperChamberQ S I large j l y)
        (fun y => 1152 * K * y.1 ^ 4) x penalty := by
  dsimp only
  let C := (1 + I) * ((1 - S) / 3)
  let B := min 1 I * variance S
  let K := C - B
  have hK : 0 < K := pure_gain_pos hS hS' hI
  obtain ⟨x, hx, hh, hk, _hm, hMx, henergy⟩ :=
    mixed_global_has_profiled_chart hS hS' hI hp hw₁ hw₂ hmin
  obtain ⟨large, j, l, hg⟩ := o51_clippingChamber_covers hx hh hk
  let U : Set MixedChart := {y | 0 < y.1 ∧ 0 < mixedCross S I y}
  let V : Set MixedChart := {y | ∀ i, 0 < o51ClippingGuard large j l y i}
  have hdomain : IsOpen {y : MixedChart | 0 < y.1} :=
    isOpen_lt continuous_const continuous_fst
  have hMdiff := mixedCross_contDiffOn hS.le hS'.le I
  have hU : IsOpen U :=
    (hMdiff.continuousOn.isOpen_inter_preimage hdomain isOpen_Ioi)
  have hV : IsOpen V := o51_clippingChamber_isOpen large j l
  have hxV : x ∈ closure V := o51_clippingChamber_mem_closure hg
  have subU : U ⊆ {y : MixedChart | 0 < y.1} := fun _ hy => hy.1
  let N : MixedChart → ℝ := fun y => (paperChamberP S I large j l y) ^ 2 -
    24 * K * y.1 * paperChamberQ S I large j l y
  let D : MixedChart → ℝ := fun y => 1152 * K * y.1 ^ 4
  have hP := paperChamberP_contDiff S I large j l
  have hQ := paperChamberQ_contDiff S I large j l
  have hN : ContDiff ℝ 1 N := by dsimp [N]; fun_prop
  have hD : ContDiff ℝ 1 D := by dsimp [D]; fun_prop
  have hR : ContDiff ℝ 1 mixedInterference := by unfold mixedInterference; fun_prop
  have hRpos (y : MixedChart) (hy : y ∈ U) : 0 < mixedInterference y := by
    unfold mixedInterference
    exact mul_pos (by norm_num) (sq_pos_of_pos hy.1)
  have hDpos : 0 < D x := by dsimp [D]; positivity
  have hsm := (paperChamber_branch_agreement hS.le hS'.le hI.le hp hK large j l).2
  have hopt (y : MixedChart) (hy : y ∈ U) (u : ℝ) (hu : 0 < u) :
      C - K ≤ rayEnergy C (mixedCross S I y) (mixedPrediction S I y)
        (mixedInterference y) penalty u := by
    rw [← objective_opposite_chart hS.le hS'.le hu.le I penalty y hy.1.le]
    have hc := hmin (Real.sqrt u) (-y.1 * Real.sqrt u) (u * y.2.1) (u * y.1 * y.2.2)
    simpa [K, B, htie] using hc
  let u := mixedCross S I x / (mixedPrediction S I x + penalty * mixedInterference x)
  have htie' : rayEnergy C (mixedCross S I x) (mixedPrediction S I x)
      (mixedInterference x) penalty u = C - K := by
    rw [rayEnergy_at_profiledScale (mixed_denominator_pos hI.le hp hx)]
    change C - mixedGain S I penalty x = C - K
    rw [← henergy]
    simpa [K, B] using htie
  refine ⟨x, large, j, l, hg, hx, hMx, ?_⟩
  exact (cutoff_ray_global_tie_stationary hU hV (show x ∈ U from ⟨hx, hMx⟩) hxV
    hN.contDiffOn hD.contDiffOn (hMdiff.mono subU)
    ((mixedPrediction_contDiffOn hS.le hS'.le I).mono subU) hR.contDiffOn hsm hDpos hK
    (fun _ hy => hy.2) hRpos (fun _ hy => mixed_denominator_pos hI.le hp hy.1) hopt htie').2

/-- A positive root selected by the cutoff equations is attained by an
actual mixed network and certifies strict improvement at lower penalties. -/
theorem cutoff_candidate_realizes_tie {S I penalty : ℝ} {x : MixedChart}
    {large : Bool} {j l : Fin 4}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hg : ∀ i, 0 ≤ o51ClippingGuard large j l x i)
    (hx : 0 < x.1) (hM : 0 < mixedCross S I x)
    (hstat : let K := (1 + I) * ((1 - S) / 3) - min 1 I * variance S
      StationaryRatio
        (fun y => (paperChamberP S I large j l y) ^ 2 - 24 * K * y.1 *
          paperChamberQ S I large j l y)
        (fun y => 1152 * K * y.1 ^ 4) x penalty) :
    ∃ s > 0,
      objective S I penalty (Real.sqrt s) (-x.1 * Real.sqrt s) (s * x.2.1)
        (s * x.1 * x.2.2) = min 1 I * variance S ∧
      ∀ lower < penalty, objective S I lower (Real.sqrt s) (-x.1 * Real.sqrt s)
        (s * x.2.1) (s * x.1 * x.2.2) < min 1 I * variance S := by
  let C := (1 + I) * ((1 - S) / 3)
  let K := C - min 1 I * variance S
  have hK : 0 < K := pure_gain_pos hS hS' hI
  obtain ⟨_, hval, _⟩ := hstat
  change (paperChamberP S I large j l x) ^ 2 - 24 * K * x.1 * paperChamberQ S I large j l x =
    penalty * (1152 * K * x.1 ^ 4) at hval
  have hpq := paperPQ_eq hS.le hS'.le I x hx
  obtain ⟨hP, hQ⟩ := paperChamberPQ_eq S I hg
  have hcut := (rational_selector_identities (mixedCross S I x) (mixedPrediction S I x)
    K x.1 penalty hK hx).2
  change ((24 * x.1 * mixedCross S I x) ^ 2 -
    24 * K * x.1 * (24 * x.1 * mixedPrediction S I x)) / (1152 * K * x.1 ^ 4) =
    rayCutoff K (mixedCross S I x) (mixedPrediction S I x) (mixedInterference x) at hcut
  rw [← hpq.1, ← hpq.2, ← hP, ← hQ, hval] at hcut
  have hden : 0 < 1152 * K * x.1 ^ 4 := by positivity
  have heq := (mul_div_cancel_right₀ penalty hden.ne').symm.trans hcut
  let s := K / mixedCross S I x
  have hs : 0 < s := div_pos hK hM
  have hr : 0 < mixedInterference x := by unfold mixedInterference; positivity
  have hTie : rayEnergy C (mixedCross S I x) (mixedPrediction S I x)
      (mixedInterference x) penalty s = C - K := by
    rw [heq]
    exact (ray_at_cutoff_tie_iff _ _ _ _ _ _ hK hM hr).2 rfl
  refine ⟨s, hs, ?_, ?_⟩
  · rw [objective_opposite_chart hS.le hS'.le hs.le I penalty x hx.le]
    simpa [K, C] using hTie
  · intro lower hl
    rw [objective_opposite_chart hS.le hS'.le hs.le I lower x hx.le]
    have hd := mul_pos (sub_pos.mpr hl) (mul_pos (sq_pos_of_pos hs) hr)
    unfold rayEnergy at hTie ⊢
    dsimp [K, C] at hTie
    nlinarith only [hTie, hd]

end

#print axioms MAIS.O51Phase.mixed_global_has_profiled_chart
#print axioms MAIS.O51Phase.mixed_global_has_live_chart
#print axioms MAIS.O51Phase.mixed_global_has_profiled_polynomial_candidate
#print axioms MAIS.O51Phase.mixed_global_has_polynomial_candidate

#print axioms MAIS.O51Phase.paperGainCandidates_isGreatest_of_global

#print axioms MAIS.O51Phase.mixed_global_pure_tie_has_cutoff_candidate

#print axioms MAIS.O51Phase.cutoff_candidate_realizes_tie

end MAIS.O51Phase

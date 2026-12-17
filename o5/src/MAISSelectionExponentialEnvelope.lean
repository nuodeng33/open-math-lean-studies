module

public import MAISSelectionSlowTime
public import MAISSelectionNormalizedFlow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! The exponential radial envelope for the nonresonant O5 zero endpoint. -/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace MAIS.SelectionExponentialEnvelope

set_option maxHeartbeats 800000 in
private theorem locallyLipschitzOn_integratingFactor {s : ℝ → ℝ} {T : ℝ} (c : ℝ)
    (hs : LocallyLipschitzOn (Ici T) s) :
    LocallyLipschitzOn (Ici T) (fun t => Real.exp (c * t) * s t) := by
  let f (p : ℝ × ℝ) := Real.exp (c * p.1) * p.2
  let g (t : ℝ) := (t, s t)
  have hExp : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.exp (c * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hf : LocallyLipschitz f := (hExp.mul contDiff_snd).locallyLipschitz
  intro t ht
  obtain ⟨K, V, hV, hlipV⟩ := hs ht
  obtain ⟨L, W, hW, hlipW⟩ := hf (g t)
  have hgId : ContinuousWithinAt (fun x : ℝ => x) (Ici T) t :=
    continuousAt_id.continuousWithinAt
  have hg : ContinuousWithinAt g (Ici T) t :=
    hgId.prodMk (hs.continuousOn t ht)
  have hlipId : LipschitzOnWith 1 (fun x : ℝ => x) V := LipschitzWith.id.lipschitzOnWith
  have hlipG : LipschitzOnWith (max 1 K) g V :=
    hlipId.prodMk hlipV
  have hPre : g ⁻¹' W ∈ 𝓝[Ici T] t := hg hW
  have hMap : MapsTo g (V ∩ g ⁻¹' W) W := fun _ hx => hx.2
  have hComp : LipschitzOnWith (L * max 1 K) (f ∘ g) (V ∩ g ⁻¹' W) :=
    hlipW.comp (hlipG.mono inter_subset_left) hMap
  exact ⟨L * max 1 K, V ∩ g ⁻¹' W, inter_mem hV hPre, hComp⟩

/-- A locally Lipschitz real function with a nonpositive derivative almost
everywhere is nonincreasing on the tail. -/
theorem antitoneOn_of_ae_hasDerivAt_nonpos {f f' : ℝ → ℝ} {T : ℝ}
    (hloc : LocallyLipschitzOn (Ici T) f)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt f (f' t) t ∧ f' t ≤ 0) : AntitoneOn f (Ici T) := by
  intro a ha b hb hab
  by_contra! habf
  let S := Icc a b ∩ f ⁻¹' Iic (f a)
  have hcont : ContinuousOn f (Icc a b) := hloc.continuousOn.mono fun _ ht => ha.trans ht.1
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have haS : a ∈ S := ⟨left_mem_Icc.mpr hab, show f a ≤ f a from le_rfl⟩
  obtain ⟨r, hr⟩ := hS.exists_isGreatest ⟨a, haS⟩
  have hmem := hr.1
  have hrb : r < b := lt_of_le_of_ne hmem.1.2 fun h => (not_le_of_gt habf) (h ▸ hmem.2)
  have hrT : T ≤ r := ha.trans hmem.1.1
  obtain ⟨K, V, hV, hLip⟩ := hloc hrT
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let t := min b (r + ε / 2)
  have hrt : r < t := lt_min hrb (by linarith)
  have htb : t ≤ b := min_le_left _ _
  have hIV : Icc r t ⊆ V := by
    intro x hx
    apply hsub
    refine ⟨Metric.mem_ball.mpr ?_, hrT.trans hx.1⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2.trans (min_le_right b (r + ε / 2))]
  obtain ⟨hint, heq⟩ := SelectionSlowTime.integral_eq_sub_of_lipschitzOn hrt.le (hLip.mono hIV)
    (hder.mono fun _ h hx => (h (hrT.trans_lt hx.1)).1)
  have hNonpos : f' ≤ᵐ[volume.restrict (Icc r t)] (fun _ => 0) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hder] with x hxr hx
    exact (hx (hrT.trans_lt hxr.1)).2
  have hΔ := intervalIntegral.integral_mono_ae_restrict hrt.le hint intervalIntegrable_const hNonpos
  have htr : f t ≤ f r := by simpa [heq, sub_nonpos] using hΔ
  have htS : t ∈ S := ⟨⟨hmem.1.1.trans hrt.le, htb⟩, htr.trans hmem.2⟩
  exact hrt.not_ge (hr.2 htS)

/-- The integrating factor yields the exact shifted-time exponential upper
bound from an almost-everywhere scalar differential inequality. -/
theorem exponential_envelope {s s' : ℝ → ℝ} {T c a b : ℝ}
    (ha : T ≤ a) (hab : a ≤ b) (hloc : LocallyLipschitzOn (Ici T) s)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt s (s' t) t ∧ s' t ≤ -c * s t) :
    s b ≤ s a * Real.exp (-c * (b - a)) := by
  let w (t : ℝ) := Real.exp (c * t) * s t
  let w' (t : ℝ) := Real.exp (c * t) * (s' t + c * s t)
  have hw : ∀ᵐ t : ℝ, T < t → HasDerivAt w (w' t) t ∧ w' t ≤ 0 := by
    filter_upwards [hder] with t ht
    intro htT
    obtain ⟨hs, hsle⟩ := ht htT
    have hlin : HasDerivAt (fun u : ℝ => c * u) c t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
    have he := hlin.exp
    refine ⟨(he.mul hs).congr_deriv ?_, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_⟩
    · dsimp [w']; ring
    · linarith only [hsle]
  have hanti := antitoneOn_of_ae_hasDerivAt_nonpos (locallyLipschitzOn_integratingFactor c hloc) hw
  have h := hanti ha (ha.trans hab) hab
  calc
    s b ≤ (Real.exp (c * a) * s a) / Real.exp (c * b) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [w, mul_comm] using h)
    _ = s a * Real.exp (-c * (b - a)) := by
      rw [mul_comm (Real.exp (c * a)) (s a), mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring

/-- For `s' = -4 s (gap + s * slope)`, a positive limit of the normalized
energy gap gives exponential decay of the squared radius. -/
theorem exponential_envelope_of_gap_limit {s gap slope : ℝ → ℝ} {T L : ℝ}
    (hL : 0 < L) (hs : ∀ t, T ≤ t → 0 ≤ s t) (hloc : LocallyLipschitzOn (Ici T) s)
    (hgap : Tendsto gap atTop (𝓝 L))
    (hslope : ∀ᵐ t : ℝ, T < t → 0 ≤ slope t)
    (hder : ∀ᵐ t : ℝ, T < t → HasDerivAt s (-4 * s t * (gap t + s t * slope t)) t) :
    ∃ a ≥ T, ∀ b ≥ a, s b ≤ s a * Real.exp (-(2 * L) * (b - a)) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hgap.eventually_const_lt (show L / 2 < L by linarith))
  let a := max T U
  have haT : T ≤ a := le_max_left _ _
  have haU : U ≤ a := le_max_right _ _
  refine ⟨a, haT, fun b hb => exponential_envelope (T := a)
    (s' := fun t => -4 * s t * (gap t + s t * slope t)) le_rfl hb
    (hloc.mono fun _ hx => haT.trans hx) ?_⟩
  filter_upwards [hder, hslope] with t ht htSlope
  intro hat
  have htT := haT.trans_lt hat
  have hst := hs t htT.le
  have hfactor : L / 2 ≤ gap t + s t * slope t :=
    (hU t (haU.trans hat.le)).le.trans (le_add_of_nonneg_right (mul_nonneg hst (htSlope htT)))
  have hmul := mul_le_mul_of_nonpos_left hfactor (show -4 * s t ≤ 0 by nlinarith)
  exact ⟨ht htT, by nlinarith only [hmul]⟩

open MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow in
/-- The squared radius is locally Lipschitz along the integral form of an
actual Clarke trajectory. -/
theorem locallyLipschitzOn_normSq_of_integral_velocity {I G : Type*}
    [Fintype I] [Fintype G] [Group G] (rate T : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b - p a) :
    LocallyLipschitzOn (Ici T) (fun t => normSq (p t)) := by
  intro t ht
  let b := t + 1
  have hTb : T ≤ b := ht.trans (lt_add_one t).le
  have hV : Icc T b ∈ 𝓝[Ici T] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))
  obtain ⟨K, hK⟩ := trajectory_lipschitz_of_integral_velocity rate T p v hp hvel hflow
    (a := T) (b := b) le_rfl hTb (fun a d ha _ had => hFTC a d ha.1 had)
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  have hMap : MapsTo p (Icc T b) (Metric.closedBall 0 R) := fun t ht => by
    simpa [Metric.mem_closedBall] using hR t ht
  obtain ⟨C0, hC0⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) 0 R
  obtain ⟨C1, hC1⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) 1 R
  refine ⟨C1 * K + C0 * K, Icc T b, hV, ?_⟩
  convert (hC1.comp hK hMap).sub (hC0.comp hK hMap) using 1
  funext x
  simp [objective, MAIS.Decay.decayObjective, normSq]

open MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow in
/-- On an actual positive-radius Clarke trajectory, a positive limit of the
normalized energy gap gives exponential decay of the squared radius. -/
theorem normSq_exponential_envelope_of_energyGap_limit {I G : Type*}
    [Fintype I] [Fintype G] [Group G] (rate T : ℝ) (p v : ℝ → Params I G) {L : ℝ}
    (hL : 0 < L) (hpos : ∀ t, T ≤ t → 0 < normSq (p t)) (hp : ContinuousOn p (Ici T))
    (hgap : Tendsto (fun t => energyGap rate (p t)) atTop (𝓝 L))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b - p a) :
    ∃ a ≥ T, ∀ b ≥ a, normSq (p b) ≤ normSq (p a) * Real.exp (-(2 * L) * (b - a)) := by
  have hloc := locallyLipschitzOn_normSq_of_integral_velocity rate T p v hp hvel hflow hFTC
  refine exponential_envelope_of_gap_limit (slope := fun t => scaleDerivative rate (p t))
    hL (fun t ht => (hpos t ht).le) hloc hgap
    (ae_of_all _ fun t ht => scaleDerivative_nonneg rate (p t) (hpos t ht.le)) ?_
  filter_upwards [hvel, hflow] with t ht hF
  intro htT
  exact hasDerivAt_squared_radius_gap rate (ht htT) (hpos t htT.le) (hF htT)

#print axioms antitoneOn_of_ae_hasDerivAt_nonpos
#print axioms exponential_envelope
#print axioms exponential_envelope_of_gap_limit
#print axioms locallyLipschitzOn_normSq_of_integral_velocity
#print axioms normSq_exponential_envelope_of_energyGap_limit

end MAIS.SelectionExponentialEnvelope

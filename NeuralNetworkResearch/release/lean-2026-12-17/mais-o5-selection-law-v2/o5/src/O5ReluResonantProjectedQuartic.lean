import Batteries.Tactic.OpenPrivate
import O5QuarticProjectionEstimate
import O5ReluResonantSlope
import O5ResonantScaleJet

/-! Eq. (9) for each occupied original face of a genuine resonant ReLU
trajectory. The selected unit eigensphere point need not preserve the
sign cell; its quartic is evaluated on the unchanged full face plane. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder MAIS.SelectionAngularVelocity
open MAIS.SelectionUniformFace MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow
open MAIS.SelectionScaleGap MAIS.SelectionFaceProjection MAIS.O5ExponentialAngular MAIS.O5Exponential
open private MAIS.SelectionUniformFace.uniform_of_finite from MAISSelectionUniformFace

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def projectedResonantBound (rate Mq Mv Me : ℝ) (f : FaceIndex I G) (r C : ℝ) : Prop :=
  let j := maskInclusion f.2
  let P := quarticPullback tableLoss (faceBilinear f.1 j)
  let A := faceOperator f.1 j
  let K := eigenspace A rate
  ∀ (x w : maskPlane f.2) (s H : ℝ), ‖x‖ = 1 → 0 < s → s ≤ 1 → s < r →
    ‖w‖ ≤ s → |ray A x-rate| ≤ Mq*s^2 → |H-P x| ≤ Mv*s →
    ‖w-(2:ℝ) • (A x-ray A x • x)+s • tangentProjector x (gradient P x)‖ ≤ Me*s^2 →
    let y := normalizedProjection K x
    y ∈ K ∧ ‖y‖ = 1 ∧ ‖x-y‖ ≤ C*s ∧
    |H-P y| ≤ C*s ∧
    ‖(tangentSpace K y).starProjection (gradient P y)‖ ≤ ‖w‖/s+C*s

theorem uniform_projected_resonant_bound (rate Mq Mv Me : ℝ)
    (hMq : 0 ≤ Mq) (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me) :
    ∃ r C, 0 < r ∧ 0 ≤ C ∧ ∀ f : FaceIndex I G, projectedResonantBound rate Mq Mv Me f r C := by
  apply MAIS.SelectionUniformFace.uniform_of_finite (projectedResonantBound rate Mq Mv Me)
  · intro f
    obtain ⟨r,hr,C,hC,hh⟩ := quartic_projection_estimate tableLoss
      (faceBilinear f.1 (maskInclusion f.2)) (faceOperator f.1 (maskInclusion f.2))
      (faceOperator_symmetric f.1 (maskInclusion f.2)) rate Mq Mv Me hMq hMv hMe
    exact ⟨r,C,hr,hC,hh⟩
  · intro f r r' C C' hr hC hh x w s H hx hs hs1 hsR hw hq hV hE
    have hA := hh x w s H hx hs hs1 (hsR.trans_le hr) hw hq hV hE
    exact ⟨hA.1,hA.2.1,hA.2.2.1.trans (mul_le_mul_of_nonneg_right hC hs.le),
      hA.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC hs.le),
      hA.2.2.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right hC hs.le) _)⟩

theorem ae_actual_resonant_projected_quartic (rate T B : ℝ) (p v : ℝ → Params I G)
    (hB : 0 ≤ B) (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t)) :
    ∃ R ≥ T, ∃ C ≥ 0, ∀ᵐ t : ℝ, R < t →
      let f := physicalIndex (p t)
      let j := maskInclusion f.2
      let A := faceOperator f.1 j
      let P := quarticPullback tableLoss (faceBilinear f.1 j)
      let K := eigenspace A rate
      let s := normSq (p t)
      let H := energyGap rate (p t)/s+B*s
      let D := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s
      D ≤ 1 →
      ∃ x : maskPlane f.2, j x = direction (p t) ∧
        let y := normalizedProjection K x
        y ∈ K ∧ ‖y‖ = 1 ∧ ‖x-y‖ ≤ C*s ∧ |H-P y| ≤ C*s ∧
        ‖(tangentSpace K y).starProjection (gradient P y)‖ ≤ D+C*s := by
  classical
  obtain ⟨T₀,hT₀,L,hL,hRay⟩ :=
    ae_resonant_physical_rayleigh_bound rate T p v hpos hzero hq hvel hcl
  obtain ⟨T₁,_,Me,hMe,hAngular⟩ := ae_actual_resonant_angular_jet rate T p v hpos hzero hvel hcl
  obtain ⟨J,hJ,hJet⟩ := uniform_scale_jet (I := I) (G := G) rate
  let Mq := 2*L
  let Mv := J+Mq+B
  have hMq : 0 ≤ Mq := by dsimp [Mq]; positivity
  have hMv : 0 ≤ Mv := by dsimp [Mv]; positivity
  obtain ⟨r,C,hr,hC,hProjection⟩ :=
    uniform_projected_resonant_bound (I := I) (G := G) rate Mq Mv Me hMq hMv hMe
  have hS : Tendsto (fun t => normSq (p t)) atTop (𝓝 0) := by
    have h : Continuous (normSq : Params I G → ℝ) := by
      unfold normSq networkSqNorm parameterSqNorm sqNorm
      fun_prop
    simpa [normSq,networkSqNorm,parameterSqNorm,sqNorm,Function.comp_def] using (h.tendsto 0).comp hzero
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((hS.eventually_lt_const zero_lt_one).and (hS.eventually_lt_const hr))
  let R := max (max T₀ T₁) U
  have hR₀ : T₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁ : T₁ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨R,hT₀.trans hR₀,C,hC,?_⟩
  filter_upwards [hRay,hAngular] with t hRt hAt ht
  dsimp only
  let f := physicalIndex (p t)
  let j := maskInclusion f.2
  let A := faceOperator f.1 j
  let P := quarticPullback tableLoss (faceBilinear f.1 j)
  let K := eigenspace A rate
  let s := normSq (p t)
  let H := energyGap rate (p t)/s+B*s
  let D := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s
  intro hD
  change D ≤ 1 at hD
  have hs : 0 < s := hpos t ((hT₀.trans hR₀).trans ht.le)
  obtain ⟨hs1,hsr⟩ := hU t ((le_max_right _ _).trans ht.le : U ≤ t)
  obtain ⟨x,w,hx,hx1,hw,hwSq,hqE,hA⟩ := hAt (hR₁.trans_lt ht)
  have hwSlow : ‖w‖ / s = D := by
    change _ = Real.sqrt (normSq (physicalAngularVelocity (p t) (v t)))/s
    rw [← hwSq,Real.sqrt_sq (norm_nonneg _)]
  have hwS : ‖w‖ ≤ s := by
    have hu := (div_le_iff₀ hs).mp (hwSlow.trans_le hD)
    simpa only [one_mul] using hu
  have hqFast : |ray A x-rate| ≤ Mq*s^2 := by
    rw [hqE]
    have hh := hRt (hR₀.trans_lt ht)
    rw [←hwSq] at hh
    dsimp only [Mq,s]
    have hu := pow_le_pow_left₀ (norm_nonneg _) hwS 2
    nlinarith only [hh,mul_le_mul_of_nonneg_left hu hL.le]
  have hMask : maskAt (direction (p t)) = f.1 := by
    let status : GateStatus I G := fun _ _ _ => none
    exact (residualMasks_positive_scale status (p t) (radius (p t))⁻¹
      (inv_pos.mpr (radius_pos hs))).1
  have hxClose : ClosedAt f.1 (j x) := by rw [hx,← hMask]; exact closedAt_maskAt _
  have hxValue : P x = SelectionVariance.tableVariance (direction (p t)) 0/2 := by
    rw [show P x = quarticPullback tableLoss (faceBilinear f.1 j) x from rfl,
      face_quartic_eq_actual_half_variance f.1 j x hxClose,hx]
  have hslope : logitSlope rate (direction (p t)) 0 = rate-ray A x := by
    have hh := (hasDerivAt_logitScale rate (direction (p t)) 0).unique
      (hasDerivAt_logitScaleObjective rate (direction (p t)).1 (direction (p t)).2.1
        (direction (p t)).2.2)
    change logitSlope rate (direction (p t)) 0 =
      rate*normSq (direction (p t))-normalizedCorrelation (p t) at hh
    rwa [normSq_direction hs,mul_one,←hqE] at hh
  have hja := (hJet (direction (p t)) s (direction_norm_le_one hs) hs hs1.le).1
  rw [lossQuotient_direction rate (p t) hs,hslope,←hxValue] at hja
  have hH : |H-P x| ≤ Mv*s := by
    have hEq : H-P x = ((energyGap rate (p t)-(rate-ray A x))/s-P x)+(rate-ray A x)/s+B*s := by
      dsimp only [H]; rw [sub_div]; ring
    have hqDiv : |(rate-ray A x)/s| ≤ Mq*s := by
      rw [abs_div,abs_of_pos hs,abs_sub_comm]
      apply (div_le_iff₀ hs).mpr
      nlinarith only [hqFast]
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    have hfirst := (abs_add_le _ _).trans (add_le_add hja hqDiv)
    rw [abs_of_nonneg (mul_nonneg hB hs.le)]
    exact (add_le_add_left hfirst _).trans_eq (by dsimp [Mv]; ring)
  obtain ⟨hy,hy1,hclose,hval,hgrad⟩ :=
    hProjection f x w s H hx1 hs hs1.le hsr hwS hqFast hH hA
  exact ⟨x,hx,hy,hy1,hclose,hval,by simpa only [hwSlow] using hgrad⟩

#print axioms ae_actual_resonant_projected_quartic
end
end MAIS.O5ResonantTaylor

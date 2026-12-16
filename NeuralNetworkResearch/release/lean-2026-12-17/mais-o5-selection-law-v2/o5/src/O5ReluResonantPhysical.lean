import Batteries.Tactic.OpenPrivate
import O5ReluPhysicalResidualFlow
import MAISSelectionScaleGap

/-! The actual normalized physical ReLU Rayleigh forms and the two exact
radial/quotient equations. No fixed gate choice is assumed. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionScaleGap MAIS.O5Exponential
open private MAIS.O5ExponentialAngular.parameterUnpack_apply
  MAIS.O5ExponentialAngular.parameterUnpack_norm from O5ReluPhysicalPackedFlow
open private MAIS.O5ExponentialAngular.physicalFaceGenerator_inner from O5ReluPhysicalFanPotential

namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def normalizedCorrelation (p : Params I G) : ℝ :=
  let x := direction p
  networkCorrelation x.1 x.2.1 x.2.2

def physicalAngularVelocity (p w : Params I G) : Params I G :=
  (radius p)⁻¹ • (w - euclideanCovector w (direction p) • direction p)

theorem packed_sq_norm (p : Params I G) : ‖parameterUnpack p‖^2 = normSq p := by
  rw [MAIS.O5ExponentialAngular.parameterUnpack_norm,Real.sq_sqrt (normSq_nonneg _)]

omit [Group G] in
theorem direction_norm_le_one {p : Params I G} (hp : 0 < normSq p) : ‖direction p‖ ≤ 1 := by
  have h := norm_sq_le_normSq (direction p)
  rw [normSq_direction hp] at h
  nlinarith [norm_nonneg (direction p)]

/-- The rate-shifted generator is twice the actual centered correlation
minus twice the decay rate on the normalized physical parameters. -/
theorem physicalRay_eq_correlation (rate : ℝ) (p : Params I G) (hp : 0 < normSq p) :
    ray (physicalAmbientGenerator rate (physicalIndex p)) (unit (parameterUnpack p)) =
      2*(normalizedCorrelation p - rate) := by
  classical
  let x := direction p
  let a := (radius p)⁻¹
  have ha : 0 < a := inv_pos.mpr (radius_pos hp)
  let σ : GateStatus I G := fun _ _ _ => none
  have hm : physicalIndex x = physicalIndex p := by
    have h := residualMasks_positive_scale σ p a ha
    apply Prod.ext
    · exact h.1
    · funext i j k
      have hijk := congrFun (congrFun (congrFun h.2 i) j) k
      simpa [σ,residualTied,physicalIndex,tiedMask,x,a,direction] using hijk
  rw [← hm]
  let f := physicalIndex x
  have hx : MaskTangent f.2 x := by
    intro i j k hz
    exact of_decide_eq_true hz
  let X := maskCoordinates f.2 x hx
  have hC : x = maskInclusion f.2 X := (parameterTables_pack x).symm
  have hxP : unit (parameterUnpack p) = (X : ParameterSpace I G) := by
    change unit (parameterUnpack p) = packParameters x
    rw [← MAIS.O5ExponentialAngular.parameterUnpack_apply]
    change unit (parameterUnpack p) = parameterUnpack (a • p)
    rw [map_smul,unit,MAIS.O5ExponentialAngular.parameterUnpack_norm]
    rfl
  have hX : ‖(X : ParameterSpace I G)‖ = 1 := by
    rw [← hxP]
    apply norm_unit
    exact norm_ne_zero_iff.mp (by rw [MAIS.O5ExponentialAngular.parameterUnpack_norm]; exact (radius_pos hp).ne')
  change ray (physicalAmbientGenerator rate f) (unit (parameterUnpack p)) = _
  rw [hxP,physicalAmbientGenerator,ambientFaceOperator_ray_subtype,ray,
    MAIS.O5ExponentialAngular.physicalFaceGenerator_inner,real_inner_self_eq_norm_sq]
  have hc : ClosedAt f.1 (maskInclusion f.2 X) := hC ▸ closedAt_maskAt x
  rw [faceOperator_correlation _ _ _ hc, ← hC]
  change 2 * (tableMean (fun a c => center (rawLogits x a c) (a*c)) - rate * ‖(X : ParameterSpace I G)‖^2) = _
  rw [hX, one_pow, mul_one]
  unfold normalizedCorrelation tableMean
  rw [network_correlation_eq_centered_logits]
  rfl

omit [Group G] in
theorem physical_centered_quadratic_bound (p : Params I G) :
    ‖centeredLogits p‖ ≤ (centeredLip I G : ℝ) * normSq p := by
  let b := maskAt p
  have hs := (centeredBilinear_agrees b p (closedAt_maskAt p)).symm
  change centeredLogits p = centeredBilinear b p p at hs
  rw [hs]
  calc
    _ ≤ ‖centeredBilinear b p‖ * ‖p‖ := (centeredBilinear b p).le_opNorm p
    _ ≤ (‖centeredBilinear b‖ * ‖p‖) * ‖p‖ :=
      mul_le_mul_of_nonneg_right ((centeredBilinear b).le_opNorm p) (norm_nonneg _)
    _ = ‖centeredBilinear b‖ * ‖p‖^2 := by ring
    _ ≤ (centeredLip I G : ℝ) * normSq p :=
      mul_le_mul (centeredLip_bound b) (norm_sq_le_normSq p) (sq_nonneg _) (by positivity)

/-- Exact manuscript (3) with an explicit angular velocity instead of an
unrelated witness on each good time. -/
theorem ae_resonant_physical_radial_equations (rate T : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T)) (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t)) :
    let s t := normSq (p t)
    let d t := energyGap rate (p t)
    let j t := scaleDerivative rate (p t)
    let sd t := -4 * s t * (d t+s t*j t)
    ∀ᵐ t : ℝ, T < t →
      HasDerivAt s (sd t) t ∧
      HasDerivAt d (-normSq (physicalAngularVelocity (p t) (v t))+ j t*sd t) t := by
  dsimp only
  filter_upwards [hvel,ae_energyGap_normalized_on_tail rate T p v hp hvel hcl] with t ht h tT
  obtain ⟨z, s', hz, hs, hd, hEq⟩ := h tT (hpos t tT.le)
  have hZ : z = physicalAngularVelocity (p t) (v t) :=
    hz.unique (hasDerivAt_direction (ht tT) (hpos t tT.le))
  exact ⟨hEq ▸ hs, by simpa [hZ,hEq] using hd⟩

#print axioms physicalRay_eq_correlation
#print axioms physical_centered_quadratic_bound
#print axioms ae_resonant_physical_radial_equations
end
end MAIS.O5ExponentialAngular

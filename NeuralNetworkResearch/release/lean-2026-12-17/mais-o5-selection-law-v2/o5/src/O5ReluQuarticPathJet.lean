import Batteries.Tactic.OpenPrivate
import O5ReluQuarticAngular
import O5ReluResonantPhysical

/-! Install the angular jet in the actual mask plane of a genuine ReLU
integral Clarke path, with the original physical angular derivative. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder MAIS.SelectionAngularVelocity
open MAIS.SelectionUniformFace MAIS.SelectionEnergy MAIS.SelectionNonzeroLimit
open MAIS.SelectionNormalizedFlow MAIS.O5ExponentialAngular MAIS.O5Exponential
open private MAIS.SelectionUniformFace.uniform_of_finite MAIS.SelectionUniformFace.face_quadratic_at_point
  MAIS.SelectionUniformFace.centeredLogits_zero from MAISSelectionUniformFace

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def faceAngularJetBound (rate : ℝ) (f : FaceIndex I G) (R C : ℝ) : Prop :=
  let j := maskInclusion f.2
  let A := faceOperator f.1 j
  let P := quarticPullback tableLoss (faceBilinear f.1 j)
  ∀ (r : ℝ) (x w : maskPlane f.2), 0 < r → ‖x‖ = 1 →
    ClosedAt f.1 (j (r • x)) → (∀ v, Tangent (j (r • x)) (j v)) →
    -euclideanCovector (j w) ∈ clarke rate (j (r • x)) →
    ‖quadratic (faceBilinear f.1 j) (r • x)‖ < R →
    ‖tangentProjector x (r⁻¹ • w) - (2:ℝ) • (A x-ray A x • x) +
      r^2 • tangentProjector x (gradient P x)‖ ≤ C*r^4

theorem uniform_actual_face_angular_jet (rate : ℝ) :
    ∃ R > 0, ∃ C ≥ 0, ∀ f : FaceIndex I G, faceAngularJetBound rate f R C := by
  have hLocal (f : FaceIndex I G) : ∃ R C, 0 < R ∧ 0 ≤ C ∧ faceAngularJetBound rate f R C := by
    obtain ⟨R,hR,C,hC,h⟩ :=
      actual_face_quartic_angular rate f.1 (maskInclusion f.2) (maskInclusion_metric f.2)
    exact ⟨R,C,hR,hC,h⟩
  have hNest (f : FaceIndex I G) (R R' C C' : ℝ) (hR : R ≤ R') (hC : C' ≤ C)
      (h : faceAngularJetBound rate f R' C') : faceAngularJetBound rate f R C := by
    intro r x w hr hx hc ht hcl hSmall
    exact (h r x w hr hx hc ht hcl (hSmall.trans_le hR)).trans
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hr.le _))
  obtain ⟨R,C,hR,hC,h⟩ := MAIS.SelectionUniformFace.uniform_of_finite
    (faceAngularJetBound rate) hLocal hNest
  exact ⟨R,hR,C,hC,h⟩

theorem ae_actual_resonant_angular_jet (rate T : ℝ) (p v : ℝ → Params I G)
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t)) :
    ∃ R ≥ T, ∃ C ≥ 0, ∀ᵐ t : ℝ, R < t →
      let f := physicalIndex (p t)
      let j := maskInclusion f.2
      let A := faceOperator f.1 j
      let P := quarticPullback tableLoss (faceBilinear f.1 j)
      let s := normSq (p t)
      ∃ x z : maskPlane f.2,
        j x = direction (p t) ∧ ‖x‖ = 1 ∧
        j z = physicalAngularVelocity (p t) (v t) ∧
        ‖z‖^2 = normSq (physicalAngularVelocity (p t) (v t)) ∧
        ray A x = normalizedCorrelation (p t) ∧
        ‖z-(2:ℝ) • (A x-ray A x • x)+s • tangentProjector x (gradient P x)‖ ≤ C*s^2 := by
  classical
  obtain ⟨R₀,hR₀,C,hC,hB⟩ := uniform_actual_face_angular_jet (I := I) (G := G) rate
  have hℓ : Tendsto (fun t => ‖centeredLogits (p t)‖) atTop (𝓝 0) := by
    simpa only [MAIS.SelectionUniformFace.centeredLogits_zero,norm_zero,Function.comp_def] using
      ((continuous_centeredLogits.tendsto _).comp hzero).norm
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hℓ.eventually_lt_const hR₀)
  let R := max T U
  have hRT : T ≤ R := le_max_left _ _
  refine ⟨R,hRT,C,hC,?_⟩
  filter_upwards [hvel,hcl,ae_tangent_of_hasDerivAt p v] with t ht hctl htan htR
  dsimp only
  let f := physicalIndex (p t)
  let j := maskInclusion f.2
  let r := radius (p t)
  let y := maskCoordinates f.2 (p t) ((maskTangent_iff (p t) (p t)).2 (fun _ _ _ h => h))
  let w := maskCoordinates f.2 (v t)
    ((maskTangent_iff (p t) (v t)).2 (htan (ht (hRT.trans_lt htR))))
  let x := r⁻¹ • y
  let z := tangentProjector x (r⁻¹ • w)
  have hs := hpos t (hRT.trans htR.le)
  have hr : 0 < r := radius_pos hs
  have hjY : j y = p t := maskInclusion_coordinates _ _ _
  have hjW : j w = v t := maskInclusion_coordinates _ _ _
  have hRxy : r • x = y := by rw [show x = r⁻¹ • y from rfl,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hjX : j x = direction (p t) := by
    change j (r⁻¹ • y) = r⁻¹ • p t
    rw [map_smul,hjY]
  have hm (u : maskPlane f.2) : normSq (j u) = ‖u‖^2 := by
    rw [← euclideanCovector_apply_self,maskInclusion_metric,real_inner_self_eq_norm_sq]
  have h1 : ‖x‖ = 1 := by
    have he : ‖x‖^2 = 1 := by
      rw [← hm,hjX,normSq_direction hs]
    nlinarith only [he,norm_nonneg x]
  have hZ : j z = physicalAngularVelocity (p t) (v t) := by
    change j (tangentProjector x (r⁻¹ • w)) = _
    have hInner : inner ℝ (r⁻¹ • w) x = r⁻¹ * inner ℝ w x :=
      real_inner_smul_left w x r⁻¹
    rw [tangentProjector_apply,hInner, ← maskInclusion_metric f.2 w x,
      map_sub,map_smul,map_smul,hjW,hjX]
    simp only [physicalAngularVelocity,smul_sub,smul_smul,r]
  have hSZ : ‖z‖^2 = normSq (physicalAngularVelocity (p t) (v t)) := by rw [← hZ,hm]
  have hClose : ClosedAt f.1 (j (r • x)) := by rw [hRxy,hjY]; exact closedAt_maskAt _
  have hMask : maskAt (direction (p t)) = f.1 := by
    let status : GateStatus I G := fun _ _ _ => none
    exact (residualMasks_positive_scale status (p t) r⁻¹ (inv_pos.mpr hr)).1
  have hClosedX : ClosedAt f.1 (j x) := by rw [hjX,←hMask]; exact closedAt_maskAt _
  have hRay : ray (faceOperator f.1 j) x = normalizedCorrelation (p t) := by
    rw [ray,faceOperator_correlation _ _ _ hClosedX,hjX]
    unfold normalizedCorrelation tableMean
    rw [network_correlation_eq_centered_logits]
    rfl
  have hTan (q : maskPlane f.2) : Tangent (j (r • x)) (j q) := by
    rw [hRxy,hjY]
    exact (maskTangent_iff (p t) (j q)).1 q.property
  have hCl : -euclideanCovector (j w) ∈ clarke rate (j (r • x)) := by
    rw [hRxy,hjY,hjW]
    exact hctl (hRT.trans_lt htR)
  have hSmall : ‖quadratic (faceBilinear f.1 j) (r • x)‖ < R₀ := by
    rw [MAIS.SelectionUniformFace.face_quadratic_at_point f.1 f.2 (r • x) (p t)
      (by rw [hRxy,hjY]) (closedAt_maskAt _)]
    exact hU t ((le_max_right _ _).trans htR.le)
  have hJet := hB f r x w hr h1 hClose hTan hCl hSmall
  have hr2 : r^2 = normSq (p t) := radius_sq _
  have hr4 : r^4 = (normSq (p t))^2 := by rw [← hr2]; ring
  refine ⟨x,z,hjX,h1,hZ,hSZ,hRay,?_⟩
  simpa only [z,hr2,hr4] using hJet

#print axioms ae_actual_resonant_angular_jet
end
end MAIS.O5ResonantTaylor

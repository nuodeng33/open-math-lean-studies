module

public import MAISSelectionUniformFace
public import MAISSelectionNormalizedFlow

@[expose] public section

/-! Transport of the actual frozen-face velocity to the unit angular path. -/

open Filter MeasureTheory InnerProductSpace
open scoped Topology BigOperators
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionFace
open MAIS.SelectionFaceOperator MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder
open MAIS.SelectionNonzeroLimit MAIS.SelectionUniformFace MAIS.SelectionNormalizedFlow

namespace MAIS.SelectionAngularVelocity

noncomputable section

section Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tangentProjector (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x

theorem tangentProjector_apply (x w : E) : tangentProjector x w = w - inner ℝ w x • x := by
  simp [tangentProjector, real_inner_comm w x]

theorem tangentProjector_orthogonal {x : E} (hx : ‖x‖ = 1) (w : E) :
    inner ℝ (tangentProjector x w) x = 0 := by
  rw [tangentProjector_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
  ring

theorem tangentProjector_norm_le {x : E} (hx : ‖x‖ = 1) (w : E) :
    ‖tangentProjector x w‖ ≤ ‖w‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  simp only [← pow_two, tangentProjector_apply, norm_sub_sq_real, real_inner_smul_right,
    hx, norm_smul, Real.norm_eq_abs, mul_one, sq_abs]
  nlinarith only [sq_nonneg (inner ℝ w x)]

/-- Projecting the linear face velocity eliminates the scalar decay term. -/
theorem rescaled_tangent_velocity (A : E →L[ℝ] E) {r rate : ℝ} {x v e : E}
    (hr : 0 < r) (hx : ‖x‖ = 1) (hv : v = (2 : ℝ) • (A (r • x) - rate • (r • x)) + e) :
    r⁻¹ • tangentProjector x v = (2 : ℝ) • (A x - inner ℝ (A x) x • x) +
      r⁻¹ • tangentProjector x e := by
  have hx0 : tangentProjector x x = 0 := by
    rw [tangentProjector_apply, real_inner_self_eq_norm_sq, hx, one_pow, one_smul, sub_self]
  rw [hv, map_add, map_smul, map_sub, map_smul, map_smul, map_smul, map_smul, hx0, smul_zero,
    smul_zero, sub_zero, smul_add, smul_smul, smul_smul]
  have hcoeff : r⁻¹ * 2 * r = 2 := by
    calc
      _ = 2 * (r⁻¹ * r) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hr.ne', mul_one]
  rw [hcoeff, tangentProjector_apply]

end Linear

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

omit [Group G] in
private theorem centeredLogits_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Params I G,
    ‖centeredLogits p‖ ≤ M * normSq p := by
  classical
  let M : ℝ := ∑ b : GateMask I G, ‖centeredBilinear b‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun m _ => norm_nonneg (centeredBilinear m)
  refine ⟨M, hM, fun p => ?_⟩
  let b : GateMask I G := maskAt p
  have hn : ‖centeredBilinear b‖ ≤ M :=
    Finset.single_le_sum (f := fun m : GateMask I G => ‖centeredBilinear m‖)
      (fun m _ => norm_nonneg (centeredBilinear m)) (Finset.mem_univ b)
  have hp : quadratic (centeredBilinear b) p = centeredLogits p :=
    centeredBilinear_agrees b p (closedAt_maskAt p)
  rw [← hp, quadratic]
  calc
    _ ≤ ‖centeredBilinear b p‖ * ‖p‖ := (centeredBilinear b p).le_opNorm p
    _ ≤ (‖centeredBilinear b‖ * ‖p‖) * ‖p‖ :=
      mul_le_mul_of_nonneg_right ((centeredBilinear b).le_opNorm p) (norm_nonneg _)
    _ ≤ (M * ‖p‖) * ‖p‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_normSq p) hM

omit [Group G] in
private theorem closedAt_direction (p : Params I G) : ClosedAt (maskAt p) (direction p) := by
  intro i a b
  have h := closedAt_maskAt p i a b
  have he : gate (direction p) i a b = (radius p)⁻¹ * gate p i a b := by
    simp [gate, direction, smul_eq_mul, mul_add]
  change if maskAt p i a b then 0 ≤ gate (direction p) i a b else gate (direction p) i a b ≤ 0
  rw [he]
  have hr := inv_nonneg.mpr (Real.sqrt_nonneg (normSq p))
  cases hb : maskAt p i a b <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at h ⊢
  · exact mul_nonpos_of_nonneg_of_nonpos hr h
  · exact mul_nonneg hr h

/-- The normalized actual angular equation in the canonical tied-mask plane.
The Rayleigh coefficient is the physical centered correct-label correlation. -/
def ActualAngularEquation (C : ℝ) (p zvel : Params I G) : Prop :=
  let f : FaceIndex I G := (maskAt p, tiedMask p)
  let j := maskInclusion f.2
  let q := networkCorrelation (direction p).1 (direction p).2.1 (direction p).2.2
  ∃ x η : maskPlane f.2, j x = direction p ∧ ‖x‖ = 1 ∧ inner ℝ η x = 0 ∧
    zvel = j ((2 : ℝ) • (faceOperator f.1 j x - q • x) + η) ∧
      normSq zvel = ‖(2 : ℝ) • (faceOperator f.1 j x - q • x) + η‖ ^ 2 ∧
      ‖η‖ ≤ C * normSq p

set_option maxHeartbeats 1000000 in
/-- Normalize a pointwise actual face equation and retain the norm of the
physical centered logit tensor in the intermediate error estimate. -/
theorem angular_equation_of_actual_face {rate K M : ℝ} {p v : Params I G}
    (hK : 0 ≤ K) (hpos : 0 < normSq p) (hlog : ‖centeredLogits p‖ ≤ M * normSq p)
    (hface : ActualFaceEquation rate K p v) :
    ActualAngularEquation (K * M) p ((radius p)⁻¹ • (v - euclideanCovector v (direction p) • direction p)) := by
  let f : FaceIndex I G := (maskAt p, tiedMask p)
  let j := maskInclusion f.2
  let A := faceOperator f.1 j
  let r := radius p
  have hr : 0 < r := radius_pos hpos
  obtain ⟨u, w, e, hu, hw, hvel, herr⟩ := hface
  change j u = p at hu
  change j w = v at hw
  change w = (2 : ℝ) • (A u - rate • u) + e at hvel
  change ‖e‖ ≤ K * r * ‖centeredLogits p‖ at herr
  let x := r⁻¹ • u
  let η := r⁻¹ • tangentProjector x e
  have hux : r • x = u := by dsimp [x]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hjx : j x = direction p := by dsimp only [x]; rw [map_smul, hu]; rfl
  have hun : ‖u‖ = r := by
    have hn : normSq (j u) = ‖u‖ ^ 2 := by
      rw [← euclideanCovector_apply_self, maskInclusion_metric, real_inner_self_eq_norm_sq]
    have hn' : normSq p = ‖u‖ ^ 2 := (congrArg normSq hu).symm.trans hn
    dsimp only [r, radius]
    rw [hn', Real.sqrt_sq (norm_nonneg _)]
  have hunit : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hun, inv_mul_cancel₀ hr.ne']
  have hinner : inner ℝ η x = 0 := by
    change inner ℝ (r⁻¹ • tangentProjector x e) x = 0
    have h := real_inner_smul_left (tangentProjector x e) x (r⁻¹)
    exact h.trans (by rw [tangentProjector_orthogonal hunit, mul_zero])
  have hq : inner ℝ (A x) x = networkCorrelation (direction p).1 (direction p).2.1 (direction p).2.2 := by
    rw [network_correlation_eq_centered_logits]
    have hb : ClosedAt f.1 (j x) := by rw [hjx]; exact closedAt_direction p
    simpa only [A, hjx, tableMean, rawLogits] using faceOperator_correlation f.1 j x hb
  have hproj : j (tangentProjector x w) = v - euclideanCovector v (direction p) • direction p := by
    rw [tangentProjector_apply, map_sub, map_smul, ← maskInclusion_metric f.2, hw, hjx]
  have hvel' : w = (2 : ℝ) • (A (r • x) - rate • (r • x)) + e := by rw [hux]; exact hvel
  have hEq := rescaled_tangent_velocity A hr hunit hvel'
  have hz : r⁻¹ • (v - euclideanCovector v (direction p) • direction p) =
      j ((2 : ℝ) • (A x - networkCorrelation (direction p).1 (direction p).2.1 (direction p).2.2 • x) + η) := by
    rw [← hproj, ← map_smul, hEq, hq]
  refine ⟨x, η, hjx, hunit, hinner, hz, ?_, ?_⟩
  · rw [hz, ← euclideanCovector_apply_self, maskInclusion_metric, real_inner_self_eq_norm_sq]
  · calc
      ‖η‖ = r⁻¹ * ‖tangentProjector x e‖ := by
        dsimp only [η]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      _ ≤ r⁻¹ * ‖e‖ := mul_le_mul_of_nonneg_left (tangentProjector_norm_le hunit e) (by positivity)
      _ ≤ r⁻¹ * (K * r * ‖centeredLogits p‖) := mul_le_mul_of_nonneg_left herr (by positivity)
      _ = K * ‖centeredLogits p‖ := by rw [← mul_assoc, mul_left_comm r⁻¹ K r,
        inv_mul_cancel₀ hr.ne', mul_one]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlog hK).trans_eq (by ring)

omit [Group G] in
private theorem norm_centeredLogits_tendsto_zero (p : ℝ → Params I G) (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun t => ‖centeredLogits (p t)‖) atTop (𝓝 0) := by
  have hz : centeredLogits (0 : Params I G) = 0 := by
    funext a b c
    simp [centeredLogits, rawLogits, networkLogits, center, mean]
  simpa only [hz, norm_zero, Function.comp_def] using ((continuous_centeredLogits.tendsto _).comp hp).norm

/-- The normalized angular velocity of a shrinking Clarke trajectory, with a
uniform error constant across all tied and active masks. -/
theorem ae_angular_equation_on_shrinking_tail (rate T₀ : ℝ) (p v : ℝ → Params I G)
    (hp : Tendsto p atTop (𝓝 0))
    (hvel : ∀ᵐ t : ℝ, T₀ < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T₀ < t → -euclideanCovector (v t) ∈ clarke rate (p t)) :
    ∃ T C : ℝ, 0 ≤ C ∧ ∀ᵐ t : ℝ, T ≤ t → 0 < normSq (p t) →
      ∃ zvel, HasDerivAt (fun u => direction (p u)) zvel t ∧ ActualAngularEquation C (p t) zvel := by
  obtain ⟨M, hM, hlog⟩ := centeredLogits_bound (I := I) (G := G)
  obtain ⟨r, K, hr, hK, hface⟩ := uniform_velocity_bound (I := I) (G := G) rate
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((norm_centeredLogits_tendsto_zero p hp).eventually_lt_const hr)
  refine ⟨max (T₀ + 1) T₁, K * M, mul_nonneg hK hM, ?_⟩
  filter_upwards [hvel, hcl, ae_tangent_of_hasDerivAt p v] with t ht hct htan hT hpos
  have hT₀ : T₀ < t := (lt_add_one T₀).trans_le ((le_max_left _ _).trans hT)
  have hloc := actual_face_equation_of_uniform hface (htan (ht hT₀)) (hct hT₀)
    (hT₁ t ((le_max_right _ _).trans hT))
  exact ⟨_, hasDerivAt_direction (ht hT₀) hpos,
    angular_equation_of_actual_face hK hpos (hlog (p t)) hloc⟩

#print axioms tangentProjector_orthogonal
#print axioms tangentProjector_norm_le
#print axioms rescaled_tangent_velocity
#print axioms angular_equation_of_actual_face
#print axioms ae_angular_equation_on_shrinking_tail

end

end MAIS.SelectionAngularVelocity

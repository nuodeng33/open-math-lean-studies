module

public import O5ReluQuarticValue
public import O5ReluAnalyticFace

@[expose] public section

/-! Fourth-order approximation of the actual Euclidean angular velocity
on each original tied gate face. The estimate applies to the physical
Clarke covector even when the occupied gate face is switching. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder MAIS.O5Regular MAIS.O5ExponentialAngular

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The exact Clarke gradient gives the Taylor expansion in Euclidean
face coordinates. The error does not depend on derivatives of the mask. -/
theorem actual_face_quartic_velocity (rate : ℝ) (b : GateMask I G) (j : E →L[ℝ] Params I G)
    (hm : ∀ x y, euclideanCovector (j x) (j y) = inner ℝ x y) :
    ∃ R > 0, ∃ K ≥ 0, ∀ (r : ℝ) (x w : E), 0 < r → ‖x‖ = 1 →
      ClosedAt b (j (r • x)) → (∀ v, Tangent (j (r • x)) (j v)) →
      -euclideanCovector (j w) ∈ clarke rate (j (r • x)) →
      ‖quadratic (faceBilinear b j) (r • x)‖ < R →
      ‖w - (2*r) • (faceOperator b j x-rate • x) +
        r^3 • gradient (quarticPullback tableLoss (faceBilinear b j)) x‖ ≤ K*r^5 := by
  let B := faceBilinear b j
  let L : Tensor G → ℝ := tableLoss
  let A := faceOperator b j
  obtain ⟨R,hR,K,hK,hJet⟩ := quadratic_pullback_gradient_jet L B tableLoss_contDiff_three
  refine ⟨R,hR,K,hK,?_⟩
  intro r x w hr hx hc ht hw hSmall
  let y := r • x
  let d := InnerProductSpace.toDual ℝ E
  let P := quarticPullback L B
  let GP := gradient P x
  let L₀ := fun z => fderiv ℝ L 0 (quadratic B z)
  let Q := fun z => L (quadratic B z)
  have hEq := gradient_on_actual_gate_face j hm rate b y w hc ht hw
  let realInner : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hpen := (hasFDerivAt_quadratic realInner y).const_mul rate
  have hn : quadratic realInner = (fun z : E => ‖z‖^2) := by
    funext z; exact real_inner_self_eq_norm_sq z
  rw [hn] at hpen
  have hPenEq : rate • (realInner y + realInner.flip y) = d ((2*rate) • y) := by
    ext v
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply,
      smul_eq_mul,d,toDual_apply_apply]
    change rate * (inner ℝ y v + inner ℝ v y) = inner ℝ ((2*rate) • y) v
    simp only [y,real_inner_smul_left,real_inner_smul_right,real_inner_comm v x]
    ring
  rw [hPenEq] at hpen
  have hQL : DifferentiableAt ℝ L (quadratic B y) :=
    (tableLoss_contDiff_three (G := G)).differentiable (by norm_num) _
  have hQ := hQL.hasFDerivAt.comp y (hasFDerivAt_quadratic B y)
  have hF : fderiv ℝ (fun z => frozenObjective rate b (j z)) y =
      fderiv ℝ Q y + d ((2*rate) • y) := by
    rw [show (fun z => frozenObjective rate b (j z)) = (frozenObjective rate b ∘ j) from rfl,
      frozenObjective_on_euclidean_face rate b j hm]
    have hq : HasFDerivAt Q (fderiv ℝ Q y) y := hQ.differentiableAt.hasFDerivAt
    exact (hq.add hpen).fderiv
  have hPhysical : fderiv ℝ Q y = d (-w - (2*rate) • y) := by
    have h := congrArg d hEq
    have hG : d (gradient (fun z => frozenObjective rate b (j z)) y) =
        fderiv ℝ (fun z => frozenObjective rate b (j z)) y := by
      exact LinearIsometryEquiv.apply_symm_apply d _
    rw [hG,hF] at h
    rw [map_sub,← h]
    abel
  have hLinear : fderiv ℝ L₀ x = d ((-2:ℝ) • A x) := by
    ext v
    have h := fderiv_linearized_quadratic_apply B (fderiv ℝ L 0) x v
    simpa [L₀,A,B,L,faceOperator,d,real_inner_smul_left,Function.comp_def] using h
  have hP : fderiv ℝ P x = d GP := (LinearIsometryEquiv.apply_symm_apply d _).symm
  have hRef := hJet r x hSmall
  change ‖fderiv ℝ Q y - r • fderiv ℝ L₀ x - r^3 • fderiv ℝ P x‖ ≤ K*|r|^5*‖x‖^5 at hRef
  rw [hPhysical,hLinear,hP,← map_smul d r,← map_smul d (r^3),← map_sub d,← map_sub d,
    LinearIsometryEquiv.norm_map,abs_of_pos hr,hx,one_pow,mul_one] at hRef
  convert hRef using 1
  rw [← norm_neg]
  congr 1
  dsimp [y,A,GP,P,B,L]
  module

#print axioms actual_face_quartic_velocity
end
end MAIS.O5ResonantTaylor

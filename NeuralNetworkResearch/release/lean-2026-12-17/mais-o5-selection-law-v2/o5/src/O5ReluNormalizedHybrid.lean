import Batteries.Tactic.OpenPrivate
import O5ReluRelativePackedError

/-! Positive scaling of the physical residual changes no gate index.
Its normalized hybrid energy is exactly the switched physical
half-Rayleigh energy, not the original full-parameter mask on the
wrong unresolved face. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.O5Exponential
open private MAIS.O5ExponentialAngular.parameterUnpack_apply from O5ReluPhysicalPackedFlow
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

omit [Group G] [Fintype G] [Fintype I] in
private theorem gate_smul_exact (a : ℝ) (v : Params I G) (i : I) (j k : G) :
    gate (a • v) i j k = a*gate v i j k := by
  simp [gate,smul_eq_mul,mul_add]

omit [Group G] [Fintype G] [Fintype I] in
theorem residualMasks_positive_scale (s : GateStatus I G) (y : Params I G) (a : ℝ) (ha : 0 < a) :
    residualMask s (a • y) = residualMask s y ∧ residualTied s (a • y) = residualTied s y := by
  constructor
  · funext i j k
    unfold residualMask
    change (s i j k).getD (decide (0 ≤ gate (a • y) i j k)) =
      (s i j k).getD (decide (0 ≤ gate y i j k))
    rw [gate_smul_exact]
    by_cases hb : 0 ≤ gate y i j k
    · simp [hb,(mul_nonneg ha.le hb)]
    · have hc : ¬ 0 ≤ a * gate y i j k := not_le.mpr (mul_neg_of_pos_of_neg ha (lt_of_not_ge hb))
      simp [hb,hc]
  · funext i j k
    unfold residualTied
    rw [gate_smul_exact]
    simp [mul_eq_zero, ha.ne']

theorem normalized_hybrid_is_physical_halfRay (rate : ℝ) (s : GateStatus I G) (y : Params I G) :
    let x := unit (parameterUnpack y)
    let f : FaceIndex I G := (residualMask s y,residualTied s y)
    hybridPotential rate s x = ray (physicalAmbientGenerator rate f) x/2 := by
  dsimp only
  by_cases hy : y = 0
  · subst y
    rw [map_zero]
    have hz : hybridLogits s (0 : Params I G) = 0 := by
      funext i j k
      simp [hybridLogits]
    simp [unit,ray,hybridPotential,centeredHybrid,hz]
  have hpy : parameterUnpack y ≠ 0 := by
    intro h
    apply hy
    have h0 : parameterEquiv (parameterUnpack y) = y :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    rw [h,map_zero] at h0
    exact h0.symm
  let a := ‖parameterUnpack y‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hpy)
  have hX : packParameters (a • y) = unit (parameterUnpack y) := by
    rw [← MAIS.O5ExponentialAngular.parameterUnpack_apply]
    change parameterUnpack (a • y) = a • parameterUnpack y
    exact map_smul parameterUnpack a y
  have he := hybridPotential_is_halfRay rate s (a • y)
  dsimp only at he
  rw [hX,(residualMasks_positive_scale s y a ha).1,(residualMasks_positive_scale s y a ha).2] at he
  exact he

#print axioms normalized_hybrid_is_physical_halfRay
end
end MAIS.O5ExponentialAngular

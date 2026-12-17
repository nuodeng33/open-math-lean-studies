module

public import O5ExponentialRayleighLimit

@[expose] public section

/-! Finite face Rayleigh gaps control the logarithmic radial error by
squared angular speed and the known exponentially decaying perturbation. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]
  [FiniteDimensional ℝ E]

theorem exists_log_radial_error_bound (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric) (dStar K : ℝ) (hK : 0 ≤ K) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ i u e (z : ℝ), u ≠ 0 →
      |ray (A i) (unit u)-dStar| ≤ δ → 0 ≤ z → ‖e‖ ≤ K*z*‖u‖ →
      |logRadiusVelocity (A i) u e-dStar| ≤
        B*(‖tangentVelocity (A i) u e‖^2+z^2)+K*z := by
  let J (i : F) : E →ₗ[ℝ] E := (A i).toLinearMap
  obtain ⟨δ,hδ,hnear⟩ := MAIS.SelectionFaceRayleigh.exists_uniform_rayleigh_gap
    (H := fun _ => E) J hA dStar
  let B := (2/δ)*(1+(2*K)^2)
  have hB : 0 ≤ B := by positivity
  refine ⟨δ,B,hδ,hB,fun i u e z hu hq hz he => ?_⟩
  let x := unit u
  let q := (A i) x - ray (A i) x • x
  let v := tangentVelocity (A i) u e
  let η := removeRadial x (‖u‖⁻¹ • e)
  obtain ⟨hη,hβ⟩ := relative_to_tangent_and_radial (A i) hu he
  have hx := norm_unit hu
  have hGap : |ray (A i) x-dStar| ≤ (1/δ)*‖q‖^2 := (hnear i x hx hq).1
  have hvq : v = q+η := tangentVelocity_split (A i) u e
  have hqnorm : ‖q‖ ≤ ‖v‖+2*K*z := by
    rw [show q = v-η by rw [hvq]; abel]
    exact (norm_sub_le _ _).trans (add_le_add_right hη _)
  have hQsq := (sq_le_sq₀ (norm_nonneg q)
    (add_nonneg (norm_nonneg v) (mul_nonneg (by positivity : 0 ≤ 2*K) hz))).2 hqnorm
  have hU : (‖v‖+2*K*z)^2 ≤ 2*(‖v‖^2+(2*K)^2*z^2) := by
    nlinarith only [sq_nonneg (‖v‖-2*K*z)]
  have hCmp : ‖v‖^2+(2*K)^2*z^2 ≤ (1+(2*K)^2)*(‖v‖^2+z^2) := by
    nlinarith only [sq_nonneg z, mul_nonneg (sq_nonneg (2*K)) (sq_nonneg ‖v‖)]
  have hSize : |ray (A i) x-dStar| ≤ B*(‖v‖^2+z^2) :=
    hGap.trans ((mul_le_mul_of_nonneg_left (hQsq.trans (hU.trans
      (mul_le_mul_of_nonneg_left hCmp (by norm_num)))) (by positivity)).trans (by
        unfold B
        exact le_of_eq (by ring)))
  exact (abs_sub_le _ _ _).trans (by
    rw [add_comm (B*(‖v‖^2+z^2))]
    exact add_le_add hβ hSize)

#print axioms exists_log_radial_error_bound
end
end MAIS.O5ExponentialAngular

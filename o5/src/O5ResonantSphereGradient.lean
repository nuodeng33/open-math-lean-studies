module

public import O5ResonantUnitGradient

@[expose] public section

/-! Exact agreement between the scalar analytic extension on a
restricted Euclidean eigenspace and the actual quartic sphere gradient
used in the physical resonance proof. No gradient inequality is
postulated here. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.SelectionFaceProjection MAIS.SelectionAngularVelocity MAIS.SelectionTaylorRemainder
open MAIS.O5ExponentialAngular

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
theorem analyticAt_quarticPullback (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F) (x : E) :
    AnalyticAt ℝ (quarticPullback ℓ B) x := by
  let H := fderiv ℝ (fderiv ℝ ℓ) (0:F)
  have hQ : ContDiff ℝ ⊤ (quadratic B) := by unfold quadratic; fun_prop
  have hHQ : ContDiff ℝ ⊤ (fun x => H (quadratic B x)) := H.contDiff.comp hQ
  have hP : ContDiff ℝ ⊤ (fun x => (H (quadratic B x)) (quadratic B x) / 2) := by
    fun_prop
  exact (hP.contDiffAt (x := x)).analyticAt

omit [FiniteDimensional ℝ E] in
theorem analyticAt_normalizedQuarticOnPlane (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F)
    (K : Submodule ℝ E) {y : K} (hy : y ≠ 0) :
    AnalyticAt ℝ
      (fun z : K => quarticPullback ℓ B ((unit z : K) : E)) y :=
  (analyticAt_quarticPullback ℓ B _).comp
    (K.subtypeₗᵢ.toContinuousLinearMap.analyticAt (unit y) |>.comp (analyticAt_unit_nonzero hy))

theorem gradient_normalized_plane_eq_projected (P : E → ℝ)
    (K : Submodule ℝ E) {y : K} (hy : ‖y‖ = 1)
    (hP : DifferentiableAt ℝ P (y:E)) :
    ((gradient (fun z : K => P ((unit z : K) : E)) y : K) : E) =
      (tangentSpace K (y:E)).starProjection (gradient P (y:E)) := by
  let j := K.subtypeₗᵢ.toContinuousLinearMap
  let P₀ := P ∘ j
  have hDiff : DifferentiableAt ℝ P₀ y := hP.comp y j.differentiableAt
  let g := gradient P₀ y
  let v := tangentProjector y g
  let T := tangentSpace K (y:E)
  have hvT : (v:E) ∈ T := by
    refine ⟨v.property,?_⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℝ y v = 0
    rw [real_inner_comm]
    exact tangentProjector_orthogonal hy g
  have hResidual : ∀ w ∈ T, inner ℝ (gradient P (y:E)-(v:E)) w = 0 := by
    intro w hw
    let z : K := ⟨w,hw.1⟩
    have hZ : inner ℝ y z = 0 := by
      change inner ℝ (y:E) w = 0
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw.2
    have hInner : inner ℝ v z = inner ℝ g z := by
      change inner ℝ (tangentProjector y g) z = _
      rw [tangentProjector_apply,inner_sub_left,real_inner_smul_left,hZ,mul_zero,sub_zero]
    have hD : fderiv ℝ P₀ y z = fderiv ℝ P (y:E) w := by
      have h0 : HasFDerivAt P₀ ((fderiv ℝ P (y:E)).comp j) y :=
        hP.hasFDerivAt.comp y j.hasFDerivAt
      rw [h0.fderiv]
      rfl
    have h₁ : fderiv ℝ P₀ y z = inner ℝ g z := by
      rw [(hasGradientAt_iff_hasFDerivAt.mp hDiff.hasGradientAt).fderiv]
      rfl
    have h₂ : fderiv ℝ P (y:E) w = inner ℝ (gradient P (y:E)) w := by
      rw [(hasGradientAt_iff_hasFDerivAt.mp hP.hasGradientAt).fderiv]
      rfl
    rw [inner_sub_left,← h₂,← hD,h₁]
    change inner ℝ g z - inner ℝ v z = 0
    rw [hInner,sub_self]
  have hProj := T.eq_starProjection_of_mem_of_inner_eq_zero hvT hResidual
  change ((gradient (P₀ ∘ (unit : K → K)) y : K) : E) = T.starProjection _
  rw [gradient_normalized_energy P₀ hy hDiff]
  exact hProj.symm

#print axioms analyticAt_normalizedQuarticOnPlane
#print axioms gradient_normalized_plane_eq_projected
end
end MAIS.O5ResonantTaylor

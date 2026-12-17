module

public import O5ReluResonantEnergyLimit

@[expose] public section

/-! Local analytic normalization transports a genuine Euclidean analytic
gradient inequality to the original compact quartic eigenspheres. This
file develops the normalization/differential identities only; it does
not assert or assume the gradient inequality. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.SelectionAngularVelocity MAIS.O5ExponentialAngular

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem analyticAt_unit_nonzero {x : E} (hx : x ≠ 0) : AnalyticAt ℝ unit x := by
  have hN : AnalyticAt ℝ (fun u : E => ‖u‖^2) x :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ ⊤ (fun u : E => ‖u‖^2)).contDiffAt).analyticAt
  have hPos : 0 < ‖x‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hL : AnalyticAt ℝ (fun u : E => Real.log (‖u‖^2)) x :=
    AnalyticAt.comp (g := Real.log) (f := fun u : E => ‖u‖^(2:ℕ)) (x := x) (analyticAt_log hPos) hN
  have hC : AnalyticAt ℝ (fun u : E => Real.exp ((-1/2:ℝ) * Real.log (‖u‖^2))) x :=
    ((analyticAt_const (v := (-1/2:ℝ))).fun_mul hL).rexp'
  have hC' : AnalyticAt ℝ (fun u : E => ‖u‖⁻¹) x := by
    apply hC.congr
    filter_upwards [((continuous_norm.tendsto x).eventually_const_lt (norm_pos_iff.mpr hx))] with u hn
    apply (sq_eq_sq₀ (Real.exp_nonneg _) (inv_nonneg.mpr hn.le)).mp
    calc
      _ = Real.exp (-Real.log (‖u‖^2)) := by
        rw [pow_two,←Real.exp_add]
        congr 1
        ring
      _ = _ := by rw [Real.exp_neg,Real.exp_log (sq_pos_of_pos hn),inv_pow]
  exact hC'.fun_smul analyticAt_id

theorem hasFDerivAt_unit_eq_tangent {x : E} (hx : ‖x‖ = 1) :
    HasFDerivAt unit (tangentProjector x) x := by
  have hN := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hSq : (‖x‖^2:ℝ) ≠ 0 := by simp [hx]
  have hS := hN.sqrt hSq
  have hfun : (fun u : E => Real.sqrt (‖u‖^2)) = (fun u : E => ‖u‖) :=
    funext (fun u => Real.sqrt_sq (norm_nonneg u))
  rw [hfun] at hS
  have hR : HasFDerivAt (fun u : E => ‖u‖) ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x) x := by
    convert hS using 1
    ext w
    norm_num [hx,ContinuousLinearMap.smul_apply,smul_eq_mul] <;> ring
  have hn : ‖x‖ ≠ 0 := by simp [hx]
  have hI := (hasDerivAt_inv hn).hasFDerivAt.comp x hR
  have hU := hI.fun_smul (hasFDerivAt_id x)
  refine hU.congr_fderiv ?_
  ext w
  rw [tangentProjector_apply]
  simp [Function.comp_def,hx,sub_eq_add_neg,real_inner_comm w x]

variable [CompleteSpace E]

/-- On a unit vector, normalizing the input differentiates the ambient
gradient by exactly the tangential orthogonal projector. -/
theorem gradient_normalized_energy (P : E → ℝ) {x : E} (hx : ‖x‖ = 1)
    (hP : DifferentiableAt ℝ P x) :
    gradient (P ∘ unit) x = tangentProjector x (gradient P x) := by
  let T := tangentProjector x
  let d := InnerProductSpace.toDual ℝ E
  have hX : unit x = x := by simp [unit,hx]
  have hg : HasFDerivAt P (d (gradient P x)) (unit x) := by
    rw [hX]
    exact (hasGradientAt_iff_hasFDerivAt.mp hP.hasGradientAt)
  have hd := hg.comp x (hasFDerivAt_unit_eq_tangent hx)
  have hF : (d (gradient P x)).comp T = d (T (gradient P x)) := by
    ext w
    change inner ℝ (gradient P x) (T w) = inner ℝ (T (gradient P x)) w
    dsimp only [T]
    rw [tangentProjector_apply,tangentProjector_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_right,real_inner_smul_left,real_inner_comm w x]
    ring
  change HasFDerivAt (P ∘ unit) ((d (gradient P x)).comp T) x at hd
  rw [hF] at hd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

#print axioms analyticAt_unit_nonzero
#print axioms gradient_normalized_energy
end
end MAIS.O5ResonantTaylor

module

public import O5ExponentialAngularSlope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! A finite symmetric-face differential equation, in the same ambient
Euclidean coordinates as the physical and augmented residuals. The
normalization here uses the exact unscaled velocity, including errors. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unit (u : E) : E := ‖u‖⁻¹ • u

theorem norm_unit {u : E} (hu : u ≠ 0) : ‖unit u‖ = 1 := by
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem norm_smul_unit (u : E) : ‖u‖ • unit u = u := by
  by_cases h : u = 0
  · simp [h]
  rw [unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

def removeRadial (u v : E) : E := v - inner ℝ v u • u

theorem removeRadial_norm_le {u : E} (hu : ‖u‖ = 1) (v : E) :
    ‖removeRadial u v‖ ≤ 2*‖v‖ := by
  have h := abs_real_inner_le_norm v u
  rw [hu,mul_one] at h
  calc
   _ ≤ ‖v‖ + ‖inner ℝ v u • u‖ := norm_sub_le _ _
   _ ≤ 2*‖v‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; linarith only [h]

theorem removeRadial_orthogonal {u : E} (hu : ‖u‖ = 1) (v : E) :
    inner ℝ (removeRadial u v) u = 0 := by
  rw [removeRadial, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  ring

def ray (A : E →L[ℝ] E) (x : E) : ℝ := inner ℝ (A x) x

def tangentVelocity (A : E →L[ℝ] E) (u e : E) : E :=
  removeRadial (unit u) (A (unit u) + ‖u‖⁻¹ • e)

def logRadiusVelocity (A : E →L[ℝ] E) (u e : E) : ℝ :=
  ray A (unit u) + inner ℝ (‖u‖⁻¹ • e) (unit u)

theorem tangentVelocity_split (A : E →L[ℝ] E) (u e : E) :
    tangentVelocity A u e =
      (A (unit u) - ray A (unit u) • unit u) + removeRadial (unit u) (‖u‖⁻¹ • e) := by
  simp only [tangentVelocity, removeRadial, ray, inner_add_left, add_smul]
  abel

theorem relative_to_tangent_and_radial (A : E →L[ℝ] E) {u e : E}
    (hu : u ≠ 0) {K z : ℝ} (he : ‖e‖ ≤ K*z*‖u‖) :
    ‖removeRadial (unit u) (‖u‖⁻¹ • e)‖ ≤ 2*K*z ∧
    |logRadiusVelocity A u e - ray A (unit u)| ≤ K*z := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hη : ‖‖u‖⁻¹ • e‖ ≤ K*z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul, div_le_iff₀ hr]
    exact he
  refine ⟨(removeRadial_norm_le (norm_unit hu) _).trans ?_,?_⟩
  · linarith only [hη]
  · rw [logRadiusVelocity, add_sub_cancel_left]
    simpa only [norm_unit hu, mul_one] using (abs_real_inner_le_norm (‖u‖⁻¹ • e) (unit u)).trans
      (by rw [norm_unit hu,mul_one]; exact hη)

theorem hasDerivAt_radius_exact {u : ℝ → E} {v : E} {t : ℝ}
    (h : HasDerivAt u v t) (hu : u t ≠ 0) :
    HasDerivAt (fun s => ‖u s‖) (inner ℝ v (unit (u t))) t := by
  have hR : 0 < ‖u t‖ := norm_pos_iff.mpr hu
  have hsq := h.norm_sq
  have hroot := hsq.sqrt (sq_pos_of_pos hR).ne'
  convert hroot using 1
  · funext s
    rw [Real.sqrt_sq (norm_nonneg _)]
  · rw [unit, real_inner_smul_right, Real.sqrt_sq hR.le, real_inner_comm v (u t)]
    field_simp [hR.ne']

theorem hasDerivAt_unit_exact {u : ℝ → E} {v : E} {t : ℝ}
    (h : HasDerivAt u v t) (hu : u t ≠ 0) :
    HasDerivAt (fun s => unit (u s)) (removeRadial (unit (u t)) (‖u t‖⁻¹ • v)) t := by
  have hR : 0 < ‖u t‖ := norm_pos_iff.mpr hu
  have hρ := hasDerivAt_radius_exact h hu
  have he := (hρ.inv hR.ne').smul h
  convert he using 1
  · funext s
    rfl
  · rw [removeRadial, real_inner_smul_left]
    change _ = ‖u t‖⁻¹ • v + ((-inner ℝ v (unit (u t)))/‖u t‖^2) • u t
    have he' : ((-inner ℝ v (unit (u t)))/‖u t‖^2) * ‖u t‖ =
        -(‖u t‖⁻¹ * inner ℝ v (unit (u t))) := by field_simp [hR.ne']
    have hVec := congrArg (fun z : E => ((-inner ℝ v (unit (u t)))/‖u t‖^2) • z)
      (norm_smul_unit (u t))
    rw [← hVec,smul_smul,he',neg_smul, ← sub_eq_add_neg]

/-- The original radial and normalized differential laws from a perturbed
linear face equation, with no differentiability of the switching mask. -/
theorem normalize_linear_velocity (A : E →L[ℝ] E) {u : ℝ → E} {e : E} {t : ℝ}
    (h : HasDerivAt u (A (u t) + e) t) (hu : u t ≠ 0) :
    HasDerivAt (fun s => unit (u s)) (tangentVelocity A (u t) e) t ∧
    HasDerivAt (fun s => Real.log ‖u s‖) (logRadiusVelocity A (u t) e) t := by
  have he : ‖u t‖⁻¹ • (A (u t) + e) = A (unit (u t)) + ‖u t‖⁻¹ • e := by
    rw [unit,map_smul,smul_add]
  refine ⟨?_,?_⟩
  · simpa only [tangentVelocity,he] using hasDerivAt_unit_exact h hu
  · have hl := (hasDerivAt_radius_exact h hu).log (norm_ne_zero_iff.mpr hu)
    convert hl using 1
    rw [logRadiusVelocity,ray, ←inner_add_left,←he,real_inner_smul_left]
    ring

theorem hasDerivAt_half_ray (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    {x : ℝ → E} {t : ℝ} {v : E} (hx : HasDerivAt x v t) :
    HasDerivAt (fun u => ray A (x u)/2) (inner ℝ (A (x t)) v) t := by
  have hd := (A.hasFDerivAt.comp_hasDerivAt t hx).inner ℝ hx
  have hs : inner ℝ (A v) (x t) = inner ℝ (A (x t)) v := by
    calc
      _ = inner ℝ (x t) (A v) := real_inner_comm _ _
      _ = _ := (hA (x t) v).symm
  convert hd.div_const 2 using 1
  · funext u
    rfl
  · change _ = (inner ℝ (A (x t)) v + inner ℝ (A v) (x t))/2
    rw [hs]
    ring

#print axioms normalize_linear_velocity
#print axioms hasDerivAt_half_ray
end
end MAIS.O5ExponentialAngular

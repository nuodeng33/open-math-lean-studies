module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Transverse scaling in a split surjection. The determinant is computed
without picking volume coordinates on the kernel. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Module Metric Set
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable (D : E →L[ℝ] F) (A : F →L[ℝ] E)

def tube (R t : ℝ) := {x | ‖x - A (D x)‖ < R ∧ ‖D x‖ < t}
def squeeze (t : ℝ) : E →ₗ[ℝ] E :=
  1 + ((t - 1) • A.toLinearMap).comp D.toLinearMap

theorem squeeze_det (h : ∀ y, D (A y) = y) (t : ℝ) :
    LinearMap.det (squeeze D A t) = t ^ finrank ℝ F := by
  classical
  let e := Module.finBasis ℝ E
  let b := Module.finBasis ℝ F
  have hr : (1 : F →ₗ[ℝ] F) + D.toLinearMap.comp ((t-1) • A.toLinearMap) = t • 1 := by
    ext y
    simp [h,sub_smul]
  rw [← LinearMap.det_toMatrix e, squeeze, map_add, LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp e b e, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp b e b, ← LinearMap.toMatrix_one b, ← map_add,
    LinearMap.det_toMatrix,hr,LinearMap.det_smul,map_one,mul_one]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem squeeze_image (h : ∀ y, D (A y) = y) {R t : ℝ} (ht : 0 < t) :
    squeeze D A t '' tube D A R 1 = tube D A R t := by
  have he (x : E) : squeeze D A t x = x + (t-1) • A (D x) := rfl
  have hd (x : E) : D (squeeze D A t x) = t • D x := by
    rw [he,map_add,map_smul,h,sub_smul,one_smul]
    abel
  have hk (x : E) : squeeze D A t x - A (D (squeeze D A t x)) = x - A (D x) := by
    rw [hd,map_smul,he,sub_smul,one_smul];abel
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by rw [hk]; exact hx.1,by
      rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact mul_lt_of_lt_one_right ht hx.2⟩
  · intro hy
    let x := y + (t⁻¹-1) • A (D y)
    have hx : D x = t⁻¹ • D y := by
      unfold x
      rw [map_add,map_smul,h,sub_smul,one_smul]
      abel
    have hs : squeeze D A t x = y := by
      rw [he,hx,map_smul,smul_smul]
      unfold x
      rw [add_assoc,← add_smul,show t⁻¹-1+(t-1)*t⁻¹=0 by field_simp;ring,zero_smul,add_zero]
    refine ⟨x,⟨?_,?_⟩,hs⟩
    · rw [← hk,hs];exact hy.1
    · rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_lt_iff₀ ht,mul_one]
      exact hy.2

section
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem tube_volume (h : ∀ y, D (A y) = y) {R t : ℝ} (ht : 0 < t) :
    μ (tube D A R t) = ENNReal.ofReal (t ^ finrank ℝ F) * μ (tube D A R 1) := by
  rw [←squeeze_image D A h ht,Measure.addHaar_image_linearMap,squeeze_det D A h,abs_of_pos
    (pow_pos ht _)]
end

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tube_nhds {R t : ℝ} (hR : 0 < R) (ht : 0 < t) : tube D A R t ∈ 𝓝 0 := by
  exact inter_mem ((continuous_id.sub (A.continuous.comp D.continuous)).norm.continuousAt.eventually
    (gt_mem_nhds (by simpa using hR))) (D.continuous.norm.continuousAt.eventually
    (gt_mem_nhds (by simpa using ht)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tube_bound (R t : ℝ) : tube D A R t ⊆ ball 0 (R + ‖A‖ * t) := by
  intro x hx
  rw [mem_ball,dist_zero_right]
  calc
    ‖x‖ ≤ ‖x - A (D x)‖ + ‖A (D x)‖ := norm_le_norm_sub_add _ _
    _ < R + ‖A‖ * t := add_lt_add_of_lt_of_le hx.1
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx.2.le (norm_nonneg _)))

#print axioms tube_volume
end
end MAIS.O6

import ParityChartPolyHomogeneous

/-! Closed convex windows pulled back by the homogeneous normalization, plus
the exact absolute-continuity fact needed for discarded tie boundaries. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem proj_pullback_convex {M : HMatrix} {B A : Set Plane}
    (hB : Convex ℝ B) (hA : Convex ℝ A) (hpos : ∀ x∈B, 0<projDen M x) :
    Convex ℝ (B ∩ projMap M ⁻¹' A) := by
  intro x hx y hy a b ha hb hab
  have hz := hB hx.1 hy.1 ha hb hab
  have hd := hpos _ hz
  refine ⟨hz,?_⟩
  have hh : a*projDen M x / projDen M (a • x+b • y) +
      b*projDen M y / projDen M (a • x+b • y)=1 := by
    rw [←add_div,←projDen_affine M a b hab,div_self hd.ne']
  have ht := hA hx.2 hy.2 (div_nonneg (mul_nonneg ha (hpos _ hx.1).le) hd.le)
    (div_nonneg (mul_nonneg hb (hpos _ hy.1).le) hd.le) hh
  change projMap M (a • x+b • y) ∈ A
  convert ht using 1
  rw [projMap,projNum_affine M a b hab,←den_smul_proj (hpos _ hx.1).ne',
    ←den_smul_proj (hpos _ hy.1).ne',smul_add]
  simp only [smul_smul]
  congr 2 <;> ring

theorem proj_inverse_analytic (M : HPlane ≃L[ℝ] HPlane) {x : Plane}
    (hx : projDen M.toContinuousLinearMap x ≠ 0) :
    AnalyticAt ℝ (projMap M.symm.toContinuousLinearMap) (projMap M.toContinuousLinearMap x) := by
  apply proj_analytic
  rw [projDen_inverse M hx]
  exact inv_ne_zero hx

theorem proj_inverse_jac_cont (M : HPlane ≃L[ℝ] HPlane) {B : Set Plane}
    (hpos : ∀ x∈B, 0<projDen M.toContinuousLinearMap x) :
    ContinuousOn (fun y => |(fderiv ℝ (projMap M.symm.toContinuousLinearMap) y).det|)
      (projMap M.toContinuousLinearMap '' B) := by
  rintro _ ⟨x,hx,rfl⟩
  have h : ContDiffAt ℝ 1 (projMap M.symm.toContinuousLinearMap) (projMap M.toContinuousLinearMap x) :=
    (proj_inverse_analytic M (hpos _ hx).ne').contDiffAt
  exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
    (h.fderiv_right (m:=0) (by norm_num)).continuousAt).abs).continuousWithinAt

theorem proj_preimage_ae (M : HPlane ≃L[ℝ] HPlane) {A : Plane → Prop}
    (hA : ∀ᵐ y : Plane ∂volume, A y) :
    ∀ᵐ x : Plane ∂volume, projDen M.toContinuousLinearMap x ≠ 0 →
      A (projMap M.toContinuousLinearMap x) := by
  rw [ae_iff]
  have hv : (volume : Measure Plane) {y | ¬ A y}=0 := ae_iff.mp hA
  let S : Set Plane := {y | ¬A y} ∩ {y | projDen M.symm.toContinuousLinearMap y ≠ 0}
  have hz : (volume : Measure Plane) S = 0 := measure_mono_null inter_subset_left hv
  have hd : DifferentiableOn ℝ (projMap M.symm.toContinuousLinearMap) S :=
    fun _ hy => (proj_analytic _ hy.2).differentiableAt.differentiableWithinAt
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume : Measure Plane) hd hz)
  intro x hx
  rw [mem_setOf_eq,_root_.not_imp] at hx
  refine ⟨projMap M.toContinuousLinearMap x,⟨hx.2,?_⟩,proj_inverse M hx.1⟩
  change projDen M.symm.toContinuousLinearMap (projMap M.toContinuousLinearMap x) ≠ 0
  rw [projDen_inverse M hx.1]
  exact inv_ne_zero hx.1

theorem closed_linear_guards (T : Set (HPlane →L[ℝ] ℝ)) :
    IsClosed {x : Plane | ∀ l∈T, 0≤l (hpoint x)} := by
  have h : {x : Plane | ∀ l∈T, 0≤l (hpoint x)} = ⋂ l : T, {x : Plane | 0≤l.1 (hpoint x)} := by
    ext x; simp only [mem_setOf_eq,mem_iInter,Subtype.forall]
  rw [h]
  exact isClosed_iInter fun l => isClosed_le continuous_const
    (l.1.continuous.comp (continuous_const.prodMk continuous_id))

theorem convex_linear_guards (T : Set (HPlane →L[ℝ] ℝ)) :
    Convex ℝ {x : Plane | ∀ l∈T, 0≤l (hpoint x)} := by
  intro x hx y hy a b ha hb hab l hl
  rw [hpoint_affine a b hab,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l hl)) (mul_nonneg hb (hy l hl))

#print axioms proj_pullback_convex
#print axioms proj_preimage_ae


end MAIS.CoinLine.ParityChart

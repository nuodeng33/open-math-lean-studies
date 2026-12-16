import ParityProjective
import ParityChartC3FullGuards

/-! The homogeneous matrix block used in the C.5 weak closed-cell system. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

abbrev HPlane := ℝ × Plane
abbrev HMatrix := HPlane →L[ℝ] HPlane

def hpoint (x : Plane) : HPlane := (1,x)
def projDen (M : HMatrix) (x : Plane) := (M (hpoint x)).1
def projNum (M : HMatrix) (x : Plane) := (M (hpoint x)).2
def projMap (M : HMatrix) (x : Plane) := (projDen M x)⁻¹ • projNum M x

theorem hpoint_affine (a b : ℝ) (hab : a+b=1) (x y : Plane) :
    hpoint (a • x+b • y)= a • hpoint x+b • hpoint y := by
  apply Prod.ext
  · simpa [hpoint] using hab.symm
  · rfl

theorem projDen_affine (M : HMatrix) (a b : ℝ) (hab : a+b=1) (x y : Plane) :
    projDen M (a • x+b • y)=a*projDen M x+b*projDen M y := by
  rw [projDen,hpoint_affine a b hab,map_add,map_smul,map_smul]
  rfl

theorem projNum_affine (M : HMatrix) (a b : ℝ) (hab : a+b=1) (x y : Plane) :
    projNum M (a • x+b • y)=a • projNum M x+b • projNum M y := by
  rw [projNum,hpoint_affine a b hab,map_add,map_smul,map_smul]
  rfl

theorem den_smul_proj {M : HMatrix} {x : Plane} (hd : projDen M x ≠ 0) :
    projDen M x • projMap M x = projNum M x := by rw [projMap,smul_smul,mul_inv_cancel₀ hd,one_smul]

theorem homogeneous_normalization {M : HMatrix} {x : Plane} (hd : projDen M x ≠ 0) :
    projDen M x • hpoint (projMap M x)=M (hpoint x) := by
  apply Prod.ext
  · change projDen M x*1=projDen M x
    exact mul_one _
  · exact den_smul_proj hd

theorem proj_comp_den {M N : HMatrix} {x : Plane} (hd : projDen N x ≠ 0) :
    projDen (M.comp N) x=projDen N x*projDen M (projMap N x) := by
  have h := congrArg (fun v => (M v).1) (homogeneous_normalization hd)
  simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h
  exact h.symm

theorem proj_comp_map {M N : HMatrix} {x : Plane} (hd : projDen N x ≠ 0)
    (he : projDen M (projMap N x) ≠ 0) :
    projMap (M.comp N) x=projMap M (projMap N x) := by
  have h : projNum (M.comp N) x=projDen N x • projNum M (projMap N x) := by
    have h := congrArg (fun v => (M v).2) (homogeneous_normalization hd)
    simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h
    exact h.symm
  rw [projMap,proj_comp_den hd,h,smul_smul]
  have hr : (projDen N x * projDen M (projMap N x))⁻¹ * projDen N x =
      (projDen M (projMap N x))⁻¹ := by field_simp [hd,he]
  rw [hr]
  rfl

theorem projDen_inverse (M : HPlane ≃L[ℝ] HPlane) {x : Plane}
    (h : projDen M.toContinuousLinearMap x ≠ 0) :
    projDen M.symm.toContinuousLinearMap (projMap M.toContinuousLinearMap x) =
      (projDen M.toContinuousLinearMap x)⁻¹ := by
  have h' := proj_comp_den (M:=M.symm.toContinuousLinearMap) h
  have hi : M.symm.toContinuousLinearMap.comp M.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ HPlane := by apply ContinuousLinearMap.ext; intro v; exact M.symm_apply_apply v
  rw [hi] at h'
  change (1:ℝ)=_ at h'
  field_simp [h]
  rw [mul_comm]
  exact h'.symm

theorem proj_inverse (M : HPlane ≃L[ℝ] HPlane) {x : Plane}
    (h : projDen M.toContinuousLinearMap x ≠ 0) :
    projMap M.symm.toContinuousLinearMap (projMap M.toContinuousLinearMap x) = x := by
  have he : projDen M.symm.toContinuousLinearMap (projMap M.toContinuousLinearMap x) ≠ 0 := by
    rw [projDen_inverse M h]
    exact inv_ne_zero h
  have h' := proj_comp_map (M:=M.symm.toContinuousLinearMap) h he
  have hi : M.symm.toContinuousLinearMap.comp M.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ HPlane := by apply ContinuousLinearMap.ext; intro v; exact M.symm_apply_apply v
  rw [hi] at h'
  simpa [projMap,projDen,projNum,hpoint] using h'.symm

theorem proj_analytic (M : HMatrix) {x : Plane} (hd : projDen M x ≠ 0) :
    AnalyticAt ℝ (projMap M) x := by
  have h : AnalyticAt ℝ hpoint x := analyticAt_const.prod analyticAt_id
  have h' : AnalyticAt ℝ (fun y => M (hpoint y)) x := (M.analyticAt (hpoint x)).comp h
  have hf : AnalyticAt ℝ (projDen M) x :=
    AnalyticAt.comp' (g := fun v : HPlane => v.1) analyticAt_fst h'
  have hg : AnalyticAt ℝ (projNum M) x :=
    AnalyticAt.comp' (g := fun v : HPlane => v.2) analyticAt_snd h'
  exact (hf.inv hd).smul hg

theorem projDen_cont (M : HMatrix) : Continuous (projDen M) :=
  continuous_fst.comp (M.continuous.comp (continuous_const.prodMk continuous_id))

theorem proj_convex (M : HMatrix) {A : Set Plane} (hc : Convex ℝ A)
    (hd : ∀ x ∈ A, 0 < projDen M x) : Convex ℝ (projMap M '' A) := by
  apply PolySize.projective_convex (A:=A) (d:=projDen M) Subset.rfl hc hd
  intro x hx y hy a b ha hb hab
  have hxy := hc hx hy ha hb hab
  refine ⟨projDen_affine M a b hab x y,?_⟩
  rw [den_smul_proj (hd _ hxy).ne',projNum_affine M a b hab,←den_smul_proj (hd _ hx).ne',
    ←den_smul_proj (hd _ hy).ne',smul_smul,smul_smul]

#print axioms proj_comp_map
#print axioms proj_inverse
#print axioms proj_analytic
#print axioms proj_convex


end MAIS.CoinLine.ParityChart

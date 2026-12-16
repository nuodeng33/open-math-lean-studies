import ParityChartC2IdealControl

/-! # True partial derivative in the transverse plane and the affine C.2 limit. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def insertX : Plane →L[ℝ] Box :=
  (0 : Plane →L[ℝ] ℝ).prod ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))

theorem insertX_apply (p : Plane) : insertX p = (0,0,p) := rfl

theorem insertX_norm : ‖insertX‖ ≤ 1 := by
  apply insertX.opNorm_le_bound zero_le_one
  intro p
  simp [insertX_apply,Prod.norm_def]

def transverseD (f : Box → Plane) (z : Box) : Plane →L[ℝ] Plane :=
  (fderiv ℝ f z).comp insertX

theorem transverseD_eq {f : Box → Plane} {z : Box} (h : DifferentiableAt ℝ f z) :
    transverseD f z = fderiv ℝ (fun x : Plane => f (z.1,z.2.1,x)) z.2.2 := by
  have hj : HasFDerivAt (fun x : Plane => (z.1,z.2.1,x)) insertX z.2.2 := by
    have h₀ : (fun x : Plane => (z.1,z.2.1,x)) =
        (fun x => (z.1,z.2.1,0)+insertX x) := by
      funext x
      rw [insertX_apply]
      simp
    rw [h₀]
    exact insertX.hasFDerivAt.const_add _
  exact (h.hasFDerivAt.comp z.2.2 hj).fderiv.symm

theorem transverseD_norm_le (f : Box → Plane) (z z' : Box) :
    ‖transverseD f z-transverseD f z'‖ ≤ ‖fderiv ℝ f z-fderiv ℝ f z'‖ := by
  have h : transverseD f z-transverseD f z' =
      (fderiv ℝ f z-fderiv ℝ f z').comp insertX := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  rw [h]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left insertX_norm
    (norm_nonneg (fderiv ℝ f z-fderiv ℝ f z'))

theorem ideal_partial_affine (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) {s : ℝ} (hq : qRay s ≠ 0) (x : Plane) :
    transverseD (idealPair b m) (0,s,x) =
      ((qRay s)^2)⁻¹ • ContinuousLinearMap.id ℝ Plane := by
  have ha : AnalyticAt ℝ (idealPair b m) (0,s,x) := by
    apply idealPair_analytic
    · rw [idealFirstRate,idealBranchRate_zero]; exact hq
    · rw [idealSecondRate_zero]; exact hq
  rw [transverseD_eq ha.differentiableAt]
  let lam : ℝ := ((qRay s)^2)⁻¹
  let C : Plane := lam • (fixedGradient b m-qRay s • fixedGradient b Length827Bridge.full)
  have he : (fun y : Plane => idealPair b m (0,s,y)) =
      (fun y => (lam • ContinuousLinearMap.id ℝ Plane) y+C) := by
    funext y
    change idealStep 0 b Length827Bridge.full (-1) s (idealStep 0 b m 1 s y) = _
    rw [ideal_small_step_limit b m hq,add_sub_assoc,smul_add]
    rfl
  rw [he]
  exact (((lam • ContinuousLinearMap.id ℝ Plane).hasFDerivAt).add_const C).fderiv

theorem actual_ideal_transverse_eq {η : ℝ} (hη : 0 < η)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis) (m : Choice)
    (s : ℝ) (z : Plane)
    (h₁ : 0 < idealFirstRate b m (η,s,z)) (h₂ : 0 < idealSecondRate b m (η,s,z)) :
    transverseD (pairPlane η b m) (0,s,z) = transverseD (idealPair b m) (η,s,z) := by
  have h1 : rate η b m 1 (0,s,z) ≠ 0 := by
    rw [idealRate_eq hη hb]
    exact h₁.ne'
  have h2 : rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (0,s,z)) ≠ 0 := by
    rw [orthoStep_zero hη hb,idealRate_eq hη hb]
    exact h₂.ne'
  rw [transverseD_eq (pairPlane_analytic h1 h2).differentiableAt,
    transverseD_eq (idealPair_analytic h₁.ne' h₂.ne').differentiableAt]
  have he : (fun x : Plane => pairPlane η b m (0,s,x)) =
      (fun x => idealPair b m (η,s,x)) := by
    funext x
    unfold pairPlane
    rw [pair_at_zero hη hb]
    rfl
  exact congrArg (fun f : Plane → Plane => fderiv ℝ f z) he

#print axioms transverseD_eq
#print axioms ideal_partial_affine
#print axioms actual_ideal_transverse_eq


end MAIS.CoinLine.ParityChart

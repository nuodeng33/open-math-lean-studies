import ParityChartPolyActual
import ParityChartPolyJac
import ParityChartC2Derivative

/-! Turn the exact physical forward transverse derivative into the one-letter
inverse density actually used by the closed weak-block transfer. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
set_option maxHeartbeats 1000000

theorem proj_inverse_det (M : HPlane ≃L[ℝ] HPlane) {x : Plane}
    (h : projDen M.toContinuousLinearMap x ≠ 0) :
    |(fderiv ℝ (projMap M.symm.toContinuousLinearMap) (projMap M.toContinuousLinearMap x)).det|=
      |(fderiv ℝ (projMap M.toContinuousLinearMap) x).det|⁻¹ := by
  let U := fderiv ℝ (projMap M.symm.toContinuousLinearMap) (projMap M.toContinuousLinearMap x)
  let V := fderiv ℝ (projMap M.toContinuousLinearMap) x
  change |U.det|=|V.det|⁻¹
  have hh : (projMap M.symm.toContinuousLinearMap ∘ projMap M.toContinuousLinearMap) =ᶠ[𝓝 x] id := by
    filter_upwards [(projDen_cont M.toContinuousLinearMap).continuousAt.eventually_ne h] with y hy
    exact proj_inverse M hy
  have hu : HasFDerivAt (projMap M.symm.toContinuousLinearMap) U (projMap M.toContinuousLinearMap x) :=
    (proj_inverse_analytic M h).differentiableAt.hasFDerivAt
  have hv : HasFDerivAt (projMap M.toContinuousLinearMap) V x :=
    (proj_analytic _ h).differentiableAt.hasFDerivAt
  have he : U.comp V=ContinuousLinearMap.id ℝ Plane := by
    rw [←((hu.comp x hv).congr_of_eventuallyEq hh.symm).fderiv,fderiv_id]
  apply eq_inv_of_mul_eq_one_left
  rw [←abs_mul]
  have he' : U.toLinearMap.comp V.toLinearMap=LinearMap.id := congrArg ContinuousLinearMap.toLinearMap he
  change |LinearMap.det U.toLinearMap*LinearMap.det V.toLinearMap|=1
  rw [←LinearMap.det_comp,he',LinearMap.det_id,abs_one]

theorem actualWeak_forward_deriv {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (hs : s∈D.span) (hq : 0<qRay s) (hB : Convex ℝ D.box)
    (m : OpenMasks b) {x : Plane} (hx : x∈D.box) :
    fderiv ℝ ((actualWeakBlocks A hs hq hB).move m) x =
      transverseD (idealPair b (openChoice m)) (η,s,x) := by
  obtain ⟨h₁,h₂⟩ := actualIdealReady A hs m hx
  let f : Plane → Box := fun y => (η,s,y)
  have hf : Continuous f := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h₁' : idealFirstRate b (openChoice m) (f x) ≠ 0 := h₁.ne'
  have h₂' : idealSecondRate b (openChoice m) (f x) ≠ 0 := h₂.ne'
  have ha₀ : ContinuousAt (idealFirstRate b (openChoice m)) (f x) :=
    (idealBranchRate_analytic b (openChoice m) 1 (f x)).continuousAt
  have ha : ContinuousAt (idealFirstRate b (openChoice m) ∘ f) x :=
    ha₀.comp hf.continuousAt
  have hb₀ : AnalyticAt ℝ (idealSecondRate b (openChoice m)) (f x) :=
    (idealBranchRate_analytic b Length827Bridge.full (-1) _).comp
      (idealHalf_analytic b (openChoice m) 1 (z:=f x) h₁')
  have hb : ContinuousAt (idealSecondRate b (openChoice m) ∘ f) x :=
    hb₀.continuousAt.comp hf.continuousAt
  have hE : (actualWeakBlocks A hs hq hB).move m=ᶠ[𝓝 x] fun y => idealPair b (openChoice m) (η,s,y) := by
    filter_upwards [ha.eventually_ne h₁',hb.eventually_ne h₂'] with y hy hy'
    change projMap (pairEquiv η b (openChoice m) hq).toContinuousLinearMap y = _
    rw [pairEquiv_map A.eta_pos A.axis_basis _ hq _ hy hy',
      pairPlane,pair_at_zero A.eta_pos A.axis_basis]
    rfl
  rw [hE.fderiv_eq]
  exact (transverseD_eq (idealPair_analytic (b:=b) (m:=openChoice m) (z:=f x) h₁' h₂').differentiableAt).symm

theorem actualWeak_oneJac {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (hs : s∈D.span) (hq : 0<qRay s) (hB : Convex ℝ D.box)
    (m : OpenMasks b) {x : Plane} (hx : x∈D.box) :
    (actualWeakBlocks A hs hq hB).oneJac m x =
      |(transverseD (idealPair b (openChoice m)) (η,s,x)).det|⁻¹ := by
  let Q := actualWeakBlocks A hs hq hB
  have hD : projDen (Q.mat m).toContinuousLinearMap x ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := actualIdealReady A hs m hx
    change projDen (pairEquiv η b (openChoice m) hq).toContinuousLinearMap x ≠ 0
    rw [pairEquiv_den b _ hq _ h₁.ne']
    exact (mul_pos h₁ h₂).ne'
  have h := proj_inverse_det (Q.mat m) hD
  change Q.oneJac m x=|(fderiv ℝ (Q.move m) x).det|⁻¹ at h
  rw [actualWeak_forward_deriv A hs hq hB m hx] at h
  exact h

#print axioms proj_inverse_det
#print axioms actualWeak_oneJac


end MAIS.CoinLine.ParityChart

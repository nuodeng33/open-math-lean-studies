import ParityChartTube
/-! # Injectivity of the actual frozen logistic map around any compatible terminal arc. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Chamber

def frozen4 (η : ℝ) (M : Finset Site) : Flat 1 → Flat 1 :=
  coords 1 ∘ Frozen.F η M ∘ (coords 1).symm

theorem frozen_analytic (η : ℝ) (M : Finset Site) :
    AnalyticOnNhd ℝ (Frozen.F η M) univ := by
  unfold Frozen.F
  exact Smooth.batch_analytic (margin_analytic x label (Frozen.K M)) _

theorem frozen4_contDiff (η : ℝ) (M : Finset Site) :
    ContDiff ℝ 1 (frozen4 η M) :=
  (coords 1).contDiff.comp (((frozen_analytic η M).contDiff :
    ContDiff ℝ 1 (Frozen.F η M)).comp (coords 1).symm.contDiff)

theorem frozen4_deriv (η : ℝ) (M : Finset Site) (x : Flat 1) :
    fderiv ℝ (frozen4 η M) x =
      (coords 1).toContinuousLinearMap.comp
        ((Frozen.D η M ((coords 1).symm x)).comp (coords 1).symm.toContinuousLinearMap) := by
  have hF := ((frozen_analytic η M ((coords 1).symm x) (mem_univ _)).differentiableAt).hasFDerivAt
  exact ((coords 1).hasFDerivAt.comp x (hF.comp x (coords 1).symm.hasFDerivAt)).fderiv

theorem flat_norm (U : State) : ‖coords 1 U‖^2 = a U^2+size (u U) := by
  rw [←real_inner_self_eq_norm_sq,coords_inner,Fin.sum_univ_one]
  simp only [dotRow,size,a,u]
  ring

theorem frozen_physical_tube {η : ℝ} {M : Finset Site} {U : Set (Flat 1)}
    (hU : Convex ℝ U) (hk : IsCompact U) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hterm : ∀ x ∈ U, let S := (coords 1).symm x
      a S = 0 ∧ q ≤ limitQ η (u S)-1 ∧
        ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2) :
    ∃ δ > 0, Set.InjOn (frozen4 η M) (Metric.thickening δ U) := by
  have hf := frozen4_contDiff η M
  refine signed_tube hU hk (hf.continuous_fderiv (by simp))
    (fun x => (hf.differentiable (by simp) x).hasFDerivAt) flip4 hq ?_
  intro x hx z
  let S := (coords 1).symm x
  let V := (coords 1).symm z
  have hx' : a S = 0 ∧ q ≤ limitQ η (u S)-1 ∧
      ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2 :=
    hterm x hx
  have hv : coords 1 V = z := (coords 1).apply_symm_apply z
  rw [frozen4_deriv,←hv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [frozen_signed_form hx'.1 hx'.2.2,flat_norm,mul_add]
  have hz : 0 ≤ size (u V) := by unfold size;positivity
  linarith only [mul_le_mul_of_nonneg_right hx'.2.1 (sq_nonneg (a V)),
    mul_le_of_le_one_left hz hq']

#print axioms frozen_physical_tube


end MAIS.CoinLine.ParityChart

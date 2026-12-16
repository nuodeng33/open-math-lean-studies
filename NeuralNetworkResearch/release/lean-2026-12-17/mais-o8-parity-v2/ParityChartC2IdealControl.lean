import ParityChartC2Compact

/-! # Ideal projective two-step family down to eta=0; actual C¹ control follows in order. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def idealHalf (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ) (z : Box) : Box :=
  (z.1,z.2.1,idealStep z.1 b m σ z.2.1 z.2.2)

def idealPair (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) : Plane :=
  (idealHalf b Length827Bridge.full (-1) (idealHalf b m 1 z)).2.2

def idealBranchRate (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ) (z : Box) : ℝ :=
  idealRate z.1 b m σ z.2.1 z.2.2

def idealFirstRate (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) :=
  idealBranchRate b m 1

def idealSecondRate (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) :=
  idealBranchRate b Length827Bridge.full (-1) (idealHalf b m 1 z)

theorem idealBranchRate_zero (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (y : ℝ × Plane) :
    idealBranchRate b m σ (0,y) = qRay y.1 := by
  simp [idealBranchRate,idealRate,sideScale]

theorem idealSecondRate_zero (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (y : ℝ × Plane) :
    idealSecondRate b m (0,y) = qRay y.1 := by
  unfold idealSecondRate
  exact idealBranchRate_zero _ _ _ _

private theorem idealS (z : Box) : AnalyticAt ℝ (fun y : Box => y.2.1) z :=
  (show AnalyticAt ℝ (fun t : ℝ × Plane => t.1) z.2 from analyticAt_fst).comp
    (show AnalyticAt ℝ (fun t : Box => t.2) z from analyticAt_snd)

private theorem idealX (z : Box) : AnalyticAt ℝ (fun y : Box => y.2.2) z :=
  (show AnalyticAt ℝ (fun t : ℝ × Plane => t.2) z.2 from analyticAt_snd).comp
    (show AnalyticAt ℝ (fun t : Box => t.2) z from analyticAt_snd)

private def idealL (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) : Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun x => ⟪planeE b (fixedGradient b m),planeE b x⟫
    map_add' := by
      intro x y
      have h := congrArg hiddenE (planeH_add b x y)
      simp only [hiddenE_add,planeH,MeasurableEquiv.apply_symm_apply] at h
      rw [h,inner_add_right]
    map_smul' := by
      intro c x
      have h := congrArg hiddenE (planeH_smul b c x)
      simp only [hiddenE_smul,planeH,MeasurableEquiv.apply_symm_apply] at h
      rw [h,real_inner_smul_right,smul_eq_mul]; rfl }

theorem idealBranchRate_analytic (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (z : Box) : AnalyticAt ℝ (idealBranchRate b m σ) z := by
  have hs := idealS z
  have hχ : AnalyticAt ℝ (fun y : Box => sideScale y.1) z := by
    unfold sideScale
    exact (analyticAt_fst.mul analyticAt_const).div analyticAt_const
      (by norm_num [L] : (2*(L:ℝ)^2) ≠ 0)
  have hI : AnalyticAt ℝ (fun y : Box => ⟪planeE b (fixedGradient b m),planeE b y.2.2⟫) z :=
    AnalyticAt.comp' (f := fun y : Box => y.2.2) ((idealL b m).analyticAt z.2.2) (idealX z)
  unfold idealBranchRate idealRate qRay
  exact ((analyticAt_const.mul (hs.pow 2)).sub analyticAt_const).sub
    ((analyticAt_const.mul (hχ.pow 2)).mul hI)

theorem idealHalf_analytic (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ)
    {z : Box} (h : idealBranchRate b m σ z ≠ 0) :
    AnalyticAt ℝ (idealHalf b m σ) z := by
  have hG : AnalyticAt ℝ (fun _ : Box => σ • fixedGradient b m) z := analyticAt_const
  have hr := (idealBranchRate_analytic b m σ z).inv h
  exact analyticAt_fst.prod ((idealS z).prod (hr.smul ((idealX z).add hG)))

theorem idealPair_analytic {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice} {z : Box}
    (h1 : idealFirstRate b m z ≠ 0) (h2 : idealSecondRate b m z ≠ 0) :
    AnalyticAt ℝ (idealPair b m) z := by
  have h := (idealHalf_analytic b Length827Bridge.full (-1) h2).comp (idealHalf_analytic b m 1 h1)
  exact AnalyticAt.comp' (g := fun t : Box => t.2.2) (idealX _) h

theorem ideal_rates_small_step (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    {K : Set (ℝ × Plane)} (hK : IsCompact K) {cap : ℝ}
    (hs : ∀ y ∈ K, 0 < qRay y.1 ∧ qRay y.1 ^ 2 < cap) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ y ∈ K, 0 < idealFirstRate b m (η,y) ∧
      0 < idealSecondRate b m (η,y) ∧
      idealFirstRate b m (η,y)*idealSecondRate b m (η,y) < cap := by
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have h₁ : 0 < idealFirstRate b m (0,y) := by
    rw [idealFirstRate,idealBranchRate_zero]
    exact (hs y hy).1
  have h₂ : 0 < idealSecondRate b m (0,y) := by
    rw [idealSecondRate_zero]
    exact (hs y hy).1
  have hc : idealFirstRate b m (0,y)*idealSecondRate b m (0,y)<cap := by
    rw [idealFirstRate,idealBranchRate_zero,idealSecondRate_zero,←sq]
    exact (hs y hy).2
  have c₁ := (idealBranchRate_analytic b m 1 (0,y)).continuousAt
  have c₂ : ContinuousAt (idealSecondRate b m) (0,y) :=
    (idealBranchRate_analytic b Length827Bridge.full (-1) _).continuousAt.comp
      (idealHalf_analytic b m 1 h₁.ne').continuousAt
  exact (tendsto_const_nhds.eventually_lt c₁.tendsto h₁).and
    ((tendsto_const_nhds.eventually_lt c₂.tendsto h₂).and
      (((c₁.mul c₂).tendsto).eventually_lt tendsto_const_nhds hc))

theorem ideal_pair_small_step_C1 (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    {K : Set (ℝ × Plane)} (hK : IsCompact K)
    (hs : ∀ y ∈ K, 0 < qRay y.1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ y ∈ K,
      dist (idealPair b m (η,y)) (idealPair b m (0,y)) < ε ∧
      ‖fderiv ℝ (idealPair b m) (η,y)-fderiv ℝ (idealPair b m) (0,y)‖ < ε := by
  have h (y : ℝ × Plane) (hy : y ∈ K) : AnalyticAt ℝ (idealPair b m) (0,y) := by
    apply idealPair_analytic
    · rw [idealFirstRate,idealBranchRate_zero]; exact (hs y hy).ne'
    · rw [idealSecondRate_zero]; exact (hs y hy).ne'
  have cD (y : ℝ × Plane) (hy : y ∈ K) :
      ContinuousAt (fderiv ℝ (idealPair b m)) (0,y) := by
    have hD : ContDiffAt ℝ 1 (idealPair b m) (0,y) := (h y hy).contDiffAt
    exact (hD.fderiv_right (m:=0) (by norm_num)).continuousAt
  filter_upwards [uniform_compact_parameter hK (fun y hy => (h y hy).continuousAt) he,
    uniform_compact_parameter hK cD he] with η hv hd y hy
  exact ⟨hv y hy,by simpa only [dist_eq_norm] using hd y hy⟩

#print axioms ideal_rates_small_step
#print axioms ideal_pair_small_step_C1


end MAIS.CoinLine.ParityChart

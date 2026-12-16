import ParityChartC1Step

/-! # Joint analyticity of the exact frozen C.1 remainders in (r,s,x).
The small step eta and the basis remain parameters. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

private def gateL (i : Site) : Hidden3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun U => g U i
    map_add' := by intro a b; simp [g,gate]; ring
    map_smul' := by intro a U; exact scaled_gate a U _ }

private def planeHL (b : OrthonormalBasis (Fin 3) ℝ E3) : Plane →L[ℝ] Hidden3 :=
  LinearMap.toContinuousLinearMap
  {toFun := planeH b, map_add' := planeH_add b, map_smul' := planeH_smul b}

private def terminalL (η : ℝ) : ℝ →L[ℝ] Hidden3 :=
  LinearMap.toContinuousLinearMap
  {toFun := terminal η, map_add' := terminal_add η, map_smul' := terminal_smul η}

private def planeOfL (b : OrthonormalBasis (Fin 3) ℝ E3) : Hidden3 →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
  {toFun := planeOf b
   map_add' := by intros; simp [planeOf,hiddenE_add]
   map_smul' := by intros; simp [planeOf,hiddenE_smul]}

private def longOfL (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) : Hidden3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  {toFun := longOf η b
   map_add' := by intros; simp [longOf,hiddenE_add,add_div]
   map_smul' := by intros; simp [longOf,hiddenE_smul,smul_eq_mul,mul_div_assoc]}

private theorem chartS_analytic (z : Box) : AnalyticAt ℝ (fun y : Box => y.2.1) z :=
  (show AnalyticAt ℝ (fun y : ℝ × Plane => y.1) z.2 from analyticAt_fst).comp
    (show AnalyticAt ℝ (fun y : Box => y.2) z from analyticAt_snd)

private theorem chartX_analytic (z : Box) : AnalyticAt ℝ (fun y : Box => y.2.2) z :=
  (show AnalyticAt ℝ (fun y : ℝ × Plane => y.2) z.2 from analyticAt_snd).comp
    (show AnalyticAt ℝ (fun y : Box => y.2) z from analyticAt_snd)

theorem rayGate_analytic (η : ℝ) (i : Site) (z : Box) :
    AnalyticAt ℝ (fun y : Box => rayGate η y.2.1 i) z :=
  AnalyticAt.comp' (f := fun y : Box => y.2.1)
    (((gateL i).comp (terminalL η)).analyticAt z.2.1) (chartS_analytic z)

theorem transverseGate_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (i : Site) (z : Box) :
    AnalyticAt ℝ (fun y : Box => transverseGate η b y.2.2 i) z :=
  analyticAt_const.mul (AnalyticAt.comp' (f := fun y : Box => y.2.2) (((gateL i).comp (planeHL b)).analyticAt z.2.2)
    (chartX_analytic z))

theorem gateSum_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (i : Site) (z : Box) :
    AnalyticAt ℝ (fun y : Box => rayGate η y.2.1 i+y.1*transverseGate η b y.2.2 i) z :=
  (rayGate_analytic η i z).add (analyticAt_fst.mul (transverseGate_analytic η b i z))

theorem rateError_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (z : Box) : AnalyticAt ℝ (rateError η b m σ) z := by
  unfold rateError
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  have hJ := rayGate_analytic η i z
  have hD := transverseGate_analytic η b i z
  have hG := gateSum_analytic η b i z
  have hZ : AnalyticAt ℝ (fun y => amplifiedLogit η b σ y i) z := analyticAt_const.mul hG
  apply AnalyticAt.mul analyticAt_const
  refine AnalyticAt.add ?_ ?_
  · exact (hD.mul ((analyticAt_const.mul hJ).add (analyticAt_fst.mul hD))).div
      analyticAt_const (by norm_num)
  · exact ((hG.pow 2).mul hZ).mul
      ((bendJet_analytic _).comp (analyticAt_fst.mul hZ))

theorem chartError_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (z : Box) : AnalyticAt ℝ (chartForceError η b m σ) z := by
  have hw (i : Site) : AnalyticAt ℝ (fun y => bendWeight σ y.1 (signedRow η b σ y).2 i) z := by
    have hg : AnalyticAt ℝ (fun y => g (signedRow η b σ y).2 i) z := by
      simpa only [signedRow_gate] using gateSum_analytic η b i z
    unfold bendWeight
    exact (analyticAt_const.mul hg).mul
      ((bend_analytic _).comp
        (analyticAt_const.mul ((analyticAt_const.mul analyticAt_fst).mul hg)))
  unfold chartForceError bendVector
  apply AnalyticAt.prod
  · exact Finset.analyticAt_fun_sum _ (fun i _ => hw i)
  · apply AnalyticAt.prod
    · exact Finset.analyticAt_fun_sum _ (fun i _ => (hw i).mul analyticAt_const)
    · exact Finset.analyticAt_fun_sum _ (fun i _ => (hw i).mul analyticAt_const)

theorem longError_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (z : Box) : AnalyticAt ℝ (longError η b m σ) z :=
  analyticAt_const.mul (((longOfL η b).analyticAt (chartForceError η b m σ z)).comp (chartError_analytic η b m σ z))

theorem planeError_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (z : Box) : AnalyticAt ℝ (planeError η b m σ) z :=
  (show AnalyticAt ℝ (fun _ : Box => -(η/sideScale η)) z from analyticAt_const).smul
    (((planeOfL b).analyticAt (chartForceError η b m σ z)).comp (chartError_analytic η b m σ z))

theorem chartRate_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (z : Box) : AnalyticAt ℝ (rate η b m σ) z := by
  have hq : AnalyticAt ℝ (fun y : Box => qRay y.2.1) z := by
    unfold qRay
    exact (analyticAt_const.mul ((chartS_analytic z).pow 2)).sub analyticAt_const
  have hb : AnalyticAt ℝ (fun y : Box => baseSum m (fun i => g (planeH b y.2.2) i)) z := by
    unfold baseSum
    apply Finset.analyticAt_fun_sum
    intro i _
    exact
      (analyticAt_const.mul (AnalyticAt.comp' (f := fun y : Box => y.2.2) (((gateL i).comp (planeHL b)).analyticAt z.2.2)
        (chartX_analytic z))).div analyticAt_const (show (2:ℝ) ≠ 0 by norm_num)
  exact (hq.sub (analyticAt_const.mul hb)).add (analyticAt_fst.mul (rateError_analytic η b m σ z))

#print axioms rateError_analytic
#print axioms longError_analytic
#print axioms planeError_analytic


end MAIS.CoinLine.ParityChart

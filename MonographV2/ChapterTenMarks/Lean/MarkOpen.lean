import ChamberFiveZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Matrix Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
set_option maxRecDepth 4000
abbrev Mark5 := Fin 5 → ℝ
def markMap (F:Fin 7→Raw45→ℝ)(v:Fin 5→Fin 7)(x:Raw45):Mark5:=fun j=>F (v j) x
theorem mark_open_near (F:Fin 7→Raw45→ℝ)(v:Fin 5→Fin 7)
    (ha:∀ i,AnalyticAt ℝ (F i) baseR)
    (det:Matrix.det (fun i j : Fin 5=>fderiv ℝ (F (v i)) baseR (commonV j))≠0):
    ∀ᶠ x in 𝓝 baseR, Filter.map (markMap F v) (𝓝 x) = 𝓝 (markMap F v x) :=by
  let M (x:Raw45):Matrix (Fin 5) (Fin 5) ℝ:=fun i j=>fderiv ℝ (F (v i)) x (commonV j)
  have cont(i j:Fin 5):ContinuousAt (fun x=>M x i j) baseR:=by
    have hh:= (ha (v i)).fderiv.continuousAt
    exact hh.clm_apply continuousAt_const
  have mc:ContinuousAt M baseR:=continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (cont i))
  have dc:ContinuousAt (fun x=>(M x).det) baseR:=(Continuous.matrix_det continuous_id).continuousAt.comp mc
  have hn : ∀ᶠ x in 𝓝 baseR, (M x).det≠0 :=dc.eventually (isOpen_ne.mem_nhds (show (M baseR).det≠0 from det))
  have fa:AnalyticAt ℝ (markMap F v) baseR:=analyticAt_pi_iff.mpr (fun i=>ha (v i))
  filter_upwards [hn,fa.eventually_analyticAt] with x he hx
  have cells(i j:Fin 5):fderiv ℝ (markMap F v) x (commonV j) i=M x i j:=
    (congrArg (fun L:Raw45→L[ℝ]ℝ=>L (commonV j)) (fderiv_apply hx.differentiableAt i)).symm
  apply hx.hasStrictFDerivAt.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  intro y
  have su:= Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (M x)).mpr (isUnit_iff_ne_zero.mpr he))
  obtain ⟨a,ea⟩:=su y
  use ∑ j:Fin 5,a j • commonV j
  change fderiv ℝ (markMap F v) x (∑ j:Fin 5,a j • commonV j)=y
  rw [←ea,map_sum]
  funext i
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cells]
  exact Finset.sum_congr rfl (fun j _=>mul_comm (a j) (M x i j))
#print axioms mark_open_near
end
end Chapter10.WeakJacobian.Paper.Pert

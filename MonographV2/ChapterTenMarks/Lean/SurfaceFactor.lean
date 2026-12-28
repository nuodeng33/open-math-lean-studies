import ActualPairLinks
import StructureCompetition.Transition45.AnalyticDivision
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set StructureCompetition.Transition45
noncomputable section
abbrev Plane := ℝ×ℝ
theorem plane_decompose (g:Plane→Slice3) (ag:AnalyticAt ℝ g 0) (gz:g 0=0) :
    ∃ A B:Plane→Slice3, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
      ∀ᶠ z in 𝓝 (0:Plane),g z=z.1 • A z + z.2 • B z := by
  let e:ℝ→Plane:=fun x=>(x,0)
  have ae:AnalyticAt ℝ e 0:=analyticAt_id.prod analyticAt_const
  have af(i:Fin 3):AnalyticAt ℝ (fun z:Plane => g z i) 0:=(analyticAt_pi_iff.mp ag) i
  have aeF(i:Fin 3):AnalyticAt ℝ (fun x:ℝ => g (e x) i) 0:=(af i).fun_comp (f:=e) ae
  choose a aA _ az using fun i=>axis_division _ (aeF i) (congrFun gz i)
  choose b bA bz using fun i => analytic_division (P:=ℝ) (p:=0) (f:=fun z:Plane=>g z i) (af i)
  let A:Plane→Slice3:=fun z i => a i z.1
  let B:Plane→Slice3:=fun z i => b i z
  have aa:AnalyticAt ℝ A 0:=analyticAt_pi_iff.mpr (fun i=>(aA i).fun_comp (f:=Prod.fst) analyticAt_fst)
  have bb:AnalyticAt ℝ B 0:=analyticAt_pi_iff.mpr bA
  refine ⟨A,B,aa,bb,?_⟩
  have az':∀ᶠ z in 𝓝 (0:Plane),∀ i,g (e z.1) i=z.1*a i z.1 :=
    (show Tendsto (Prod.fst:Plane→ℝ) (𝓝 0) (𝓝 0) from continuous_fst.continuousAt).eventually (show ∀ᶠ t in 𝓝 (0:ℝ),∀ i:Fin 3,g (e t) i=t*a i t from Filter.eventually_all.mpr az)
  filter_upwards [az',Filter.eventually_all.mpr bz] with z h0 hx
  funext i
  change g z i=z.1*a i z.1+z.2*b i z
  have hh:=hx i;rw [← h0];change g z i=g (z.1,0) i+z.2*b i z;linarith
def gram (v w:Slice3):ℝ:=∑i,v i*w i
theorem gram_pos (v:Slice3) (h:v≠0):0<gram v v:=by
  obtain ⟨i,hi⟩:∃ i:Fin 3,v i≠0:=by by_contra! h';exact h (funext h')
  apply Finset.sum_pos' (fun j _=>mul_self_nonneg (v j))
  exact ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
theorem gram_mixed (v w:Slice3) (s:ℝ):gram (w-s•v) (w-s•v)=gram w w-2*s*gram v w+s^2*gram v v:=by
  simp only [gram,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
theorem gram_normsum (v w:Slice3) (x y:ℝ):radiusSq (x•v+y•w)=x^2*gram v v+2*x*y*gram v w+y^2*gram w w:=by
  simp only [radiusSq,gram,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
theorem gram_analytic (A B:Plane→Slice3) (a:AnalyticAt ℝ A 0) (b:AnalyticAt ℝ B 0) :
    AnalyticAt ℝ (fun z=>gram (A z) (B z)) 0 :=
  Finset.analyticAt_fun_sum _ fun i _=>((analyticAt_pi_iff.mp a) i).fun_mul ((analyticAt_pi_iff.mp b) i)
def planeLin (a b:Slice3) : Plane→L[ℝ]Slice3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
theorem derivative_of_plane_factors (g A B:Plane→Slice3) (a:AnalyticAt ℝ A 0) (b:AnalyticAt ℝ B 0)
    (eq:∀ᶠ z in 𝓝 (0:Plane),g z=z.1 • A z+z.2 • B z) :
    HasFDerivAt g (planeLin (A 0) (B 0)) 0 := by
  have dA:=hasFDerivAt_fst.smul a.differentiableAt.hasFDerivAt
  have dB:=hasFDerivAt_snd.smul b.differentiableAt.hasFDerivAt
  have de:=dA.add dB
  apply HasFDerivAt.congr_of_eventuallyEq _ eq
  simpa only [planeLin,Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add] using! de
#print axioms plane_decompose
#print axioms derivative_of_plane_factors
end
end Chapter10.WeakJacobian.Paper.Pert

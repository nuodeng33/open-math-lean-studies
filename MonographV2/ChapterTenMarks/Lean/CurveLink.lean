import SliceCharts
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Matrix StructureCompetition.Transition45
noncomputable section
def radiusSq (x:Slice3) : ℝ := ∑ i, (x i)^2
theorem axis_division (f:ℝ→ℝ) (h:AnalyticAt ℝ f 0) (zero:f 0=0) :
    ∃ η:ℝ→ℝ, AnalyticAt ℝ η 0 ∧ η 0=deriv f 0 ∧ ∀ᶠ t in 𝓝 0, f t=t*η t := by
  refine ⟨dslope f 0,h.dslope 0,dslope_same f 0,Filter.Eventually.of_forall fun t=>?_⟩
  simpa [zero] using (sub_smul_dslope f 0 t).symm
theorem radial_curve_chart (g:ℝ→Slice3) (ha:AnalyticAt ℝ g 0) (gz:g 0=0) (v:deriv g 0≠0) :
    ∃ C:OpenPartialHomeomorph ℝ ℝ, 0∈C.source ∧ C 0=0 ∧
      AnalyticAt ℝ C 0 ∧ AnalyticAt ℝ C.symm 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), radiusSq (g t)=(C t)^2 := by
  have zu (i:Fin 3) : g 0 i=0 := congrFun gz i
  have ag (i:Fin 3) : AnalyticAt ℝ (fun t=>g t i) 0 := (analyticAt_pi_iff.mp ha) i
  choose η aη dη eq using fun i=>axis_division (fun t=>g t i) (ag i) (zu i)
  let s (t:ℝ):=∑ i:Fin 3,(η i t)^2
  have ac : AnalyticAt ℝ s 0 := by unfold s; exact Finset.analyticAt_fun_sum _ fun i _ => (aη _).fun_pow 2
  have d (i:Fin 3) : deriv (fun t=>g t i) 0=deriv g 0 i :=
    ((ContinuousLinearMap.proj (R:=ℝ) i : Slice3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 ha.differentiableAt.hasDerivAt).deriv
  obtain ⟨i,hi⟩ : ∃ i:Fin 3, deriv g 0 i≠0 := by
    by_contra! h;exact v (funext h)
  have pos : 0<s 0 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (by rwa [dη,d])⟩
  let F (t:ℝ):=t*Real.sqrt (s t)
  have hs : AnalyticAt ℝ (fun t=>Real.sqrt (s t)) 0 := ((Real.contDiffAt_sqrt pos.ne').analyticAt).fun_comp ac
  have hA : AnalyticAt ℝ F 0 := analyticAt_id.fun_mul hs
  have hd:HasDerivAt F (Real.sqrt (s 0)) 0 := by
    simpa only [zero_mul,one_mul,add_zero] using ((hasDerivAt_id' (0:ℝ)).fun_mul hs.differentiableAt.hasDerivAt)
  let y:=Real.sqrt (s 0)
  have hn:y≠0 := (Real.sqrt_pos.mpr pos).ne'
  have hf' : HasStrictDerivAt F y 0 := by
    change HasStrictDerivAt F (Real.sqrt (s 0)) 0; rw [← hd.deriv]; exact hA.hasStrictDerivAt
  have hf := hf'.hasStrictFDerivAt_equiv hn
  let C:=hf.toOpenPartialHomeomorph F
  have z:F 0=0:= by simp [F]
  refine ⟨C,hf.mem_toOpenPartialHomeomorph_source,z,hA,z ▸ C.analyticAt_symm' hf.mem_toOpenPartialHomeomorph_source hA hf.hasFDerivAt.fderiv,?_⟩
  filter_upwards [Filter.eventually_all.mpr eq] with t ht
  change (∑ i,(g t i)^2)=(t*Real.sqrt (s t))^2
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  simp_rw [ht,mul_pow]
  exact (Finset.mul_sum ..).symm
#print axioms radial_curve_chart
end
end Chapter10.WeakJacobian.Paper.Pert

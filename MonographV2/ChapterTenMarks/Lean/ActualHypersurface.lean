import SchurGerms
import ChamberRank2
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
theorem kderiv {F : Raw45→Raw45} (d : DifferentiableAt ℝ F baseR) (k : Fin 45) (w:Raw45) :
  fderiv ℝ F baseR w k = fderiv ℝ (fun x=>F x k) baseR w :=
  (congrArg (fun L:Raw45→L[ℝ]ℝ => L w) (fderiv_apply d k)).symm
theorem tderiv (k:Fin 43) (w:Raw45) :
  fderiv ℝ targetOf baseR w k = fderiv ℝ (fun x=>targetOf x k) baseR w :=
  (congrArg (fun L:Raw45→L[ℝ]ℝ => L w) (fderiv_apply ordinary_analytic.differentiableAt k)).symm
theorem is_stack_deriv (u v:Raw45→ℝ) (d:DifferentiableAt ℝ (stackMoving u v) baseR)
    (w:Raw45) (z : Target) (o:fderiv ℝ targetOf baseR w=z)
    (e:errorRow u w=0∧errorRow v w=0) :
    fderiv ℝ (stackMoving u v) baseR w=insertTarget z := by
  funext k
  rw [kderiv d k w]
  by_cases hk:k.val<43
  · have ee:=congrFun o ⟨k.val,hk⟩
    rw [tderiv] at ee
    simpa [stackMoving,targetOf,Data.ordinary,hk,insertTarget] using ee
  · by_cases hj:k.val=43
    · simpa [stackMoving,hk,hj,errorRow,insertTarget] using e.1
    · simpa [stackMoving,hk,hj,errorRow,insertTarget] using e.2
def insertCL : Target→L[ℝ]Raw45 :=
  ContinuousLinearMap.pi (fun i => if h:i.val<43 then ContinuousLinearMap.proj (R:=ℝ) ⟨i.val,h⟩ else 0)
theorem insert_eval (x:Target) : insertCL x=insertTarget x := by
  funext i;by_cases h:i.val<43 <;> simp [insertCL,insertTarget,h]
set_option maxHeartbeats 1800000 in
theorem actual_section_derivative (u v:Raw45→ℝ) (g:Target→Raw45)
    (hbase:g (targetOf baseR)=baseR) (gdiff:DifferentiableAt ℝ g (targetOf baseR))
    (d:DifferentiableAt ℝ (stackMoving u v) baseR) (inj : Function.Injective (fderiv ℝ (stackMoving u v) baseR))
    (he : stackMoving u v ∘ g =ᶠ[𝓝 (targetOf baseR)] insertTarget) (j:Fin 5) :
    (fderiv ℝ g (targetOf baseR)) (d2 u v • ordinaryDir j) = adjusted u v j := by
  apply inj
  have hd := he.fderiv_eq (𝕜:=ℝ)
  have d' : DifferentiableAt ℝ (stackMoving u v) (g (targetOf baseR)) := by rw [hbase];exact d
  have eqi : fderiv ℝ insertTarget (targetOf baseR)=insertCL := by
    have ei : insertTarget=(insertCL:Target→Raw45) := (funext insert_eval).symm
    rw [ei,insertCL.fderiv]
  rw [fderiv_comp _ d' gdiff,hbase,eqi] at hd
  exact (congrArg (fun L : Target→L[ℝ]Raw45 => L (d2 u v • ordinaryDir j)) hd).trans
    ((insert_eval _).trans (is_stack_deriv u v d _ _ (ordinary_adjust ..) (cancellation ..)).symm)
set_option maxHeartbeats 1800000 in
theorem actual_projected_deriv (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (hr:∀ i,Example.R true (f i)=0)
    (fm:StrictMono f) (ha:∀ i,AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i)
    (s:Fin 35) (g:Target→Raw45)
    (hbase:g (targetOf baseR)=baseR) (gdiff:DifferentiableAt ℝ g (targetOf baseR))
    (he:stackMoving (u (label s 0)) (u (label s 1)) ∘ g =ᶠ[𝓝 (targetOf baseR)] insertTarget) (q:Fin 3) :
    d2 (u (label s 0)) (u (label s 1)) *
      (fderiv ℝ (movingNormal (u (label s 2)) ∘ g) (targetOf baseR) (ordinaryDir (cols q 2))) =
    projectedNormal u s q := by
  have A:=stackMoving_analytic _ _ (hr (label s 0)) (hr (label s 1)) _ _ (ha _) (ha _) (h0 _) (h0 _)
  have I:=stackMoving_injective _ _ (hr (label s 0)) (hr (label s 1))
    (fm.injective.ne (sorted_labels s).1.ne) _ _ (ha _) (ha _) (h0 _) (h0 _)
  have B:=(movingNormal_analytic _ (hr (label s 2)) _ (ha _) (h0 _)).differentiableAt
  have E:=actual_section_derivative _ _ g hbase gdiff A.differentiableAt I he (cols q 2)
  have B' : DifferentiableAt ℝ (movingNormal (u (label s 2))) (g (targetOf baseR)) := by rw [hbase];exact B
  rw [fderiv_comp _ B' gdiff,hbase]
  change _ * errorRow _ (fderiv ℝ g _ _) = _
  rw [←smul_eq_mul,←map_smul,←map_smul,E,detfrom]
#print axioms actual_projected_deriv
end
end Chapter10.WeakJacobian.Paper.Pert

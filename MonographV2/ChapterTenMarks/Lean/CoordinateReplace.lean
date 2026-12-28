import ChartLink
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Module
noncomputable section
def radialReplace (R:Slice3→ℝ) (k:Fin 3) (x:Slice3):Slice3:=fun i=>if i=k then R x else x i
theorem radialReplace_chart (R:Slice3→ℝ) (k:Fin 3) (y:Slice3) (ha:AnalyticAt ℝ R y)
    (hd:fderiv ℝ R y (basisVec k)≠0) :
    ∃ C:OpenPartialHomeomorph Slice3 Slice3,(C:Slice3→Slice3)=radialReplace R k ∧ y∈C.source ∧
      AnalyticAt ℝ C y ∧ AnalyticAt ℝ C.symm (C y) := by
  let H:=radialReplace R k
  have row(i:Fin 3): (fun x=>H x i)=(if i=k then R else (fun x:Slice3=>x i)):=by
    by_cases h:i=k <;> simp [H,radialReplace,h]
  have a:AnalyticAt ℝ H y:=by
    apply analyticAt_pi_iff.mpr
    intro i;rw [row];split_ifs
    · exact ha
    · exact (ContinuousLinearMap.proj (R:=ℝ) i : Slice3→L[ℝ]ℝ).analyticAt y
  let L:=fderiv ℝ H y
  have inj:Function.Injective L.toLinearMap:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change fderiv ℝ H y z=0 at hz
    have col(i:Fin 3):fderiv ℝ (fun x=>H x i) y z=0:=by
      rw [fderiv_apply a.differentiableAt i]; exact congrFun hz i
    have ze(i:Fin 3)(hi:i≠k):z i=0:=by
      have w:=col i;rw [row] at w;simp only [hi,ite_false] at w
      exact (congrArg (fun l:Slice3→L[ℝ]ℝ=>l z) (ContinuousLinearMap.proj (R:=ℝ) i : Slice3→L[ℝ]ℝ).fderiv.symm).trans w
    have zA:z=axisMap k (z k):=by
      funext i;rw [axis_at];split_ifs with e
      · rw [e]
      · exact ze i e
    have hR:=col k
    rw [row] at hR;simp only [ite_true] at hR
    have w:z k*fderiv ℝ R y (basisVec k)=0:=by
      have ev:fderiv ℝ R y z=fderiv ℝ R y (axisMap k (z k)):=congrArg _ zA
      rw [ev] at hR;exact (map_smul _ _ _).symm.trans hR
    have zk: z k=0 := (mul_eq_zero.mp w).resolve_right hd
    calc z =axisMap k (z k) :=zA
         _=0:=by simp [zk,axisMap]
  have bij:Function.Bijective L.toLinearMap:=⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  let e:Slice3≃L[ℝ]Slice3:=(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv
  have eD:fderiv ℝ H y=(e:Slice3→L[ℝ]Slice3):=rfl
  have hs:=a.hasStrictFDerivAt
  rw [eD] at hs
  let C:=hs.toOpenPartialHomeomorph H
  exact ⟨C,rfl,hs.mem_toOpenPartialHomeomorph_source,a,C.analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source a eD⟩
#print axioms radialReplace_chart
end
end Chapter10.WeakJacobian.Paper.Pert

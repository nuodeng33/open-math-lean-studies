import GermRank
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Matrix Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
abbrev Slice3 := Fin 3→ℝ
def sliceL : Slice3→L[ℝ]Target :=
 (ContinuousLinearMap.proj (R:=ℝ) 0).smulRight (ordinaryDir (cols 0 2))+
 (ContinuousLinearMap.proj (R:=ℝ) 1).smulRight (ordinaryDir (cols 1 2))+
 (ContinuousLinearMap.proj (R:=ℝ) 2).smulRight (ordinaryDir (cols 2 2))
def slice (x:Slice3) : Target := targetOf baseR+sliceL x
theorem slice_start : slice 0 = targetOf baseR := by simp [slice]
theorem sliceL_axis (q : Fin 3) : sliceL (basisVec q) = ordinaryDir (cols q 2) := by
  fin_cases q <;> simp [sliceL,basisVec]
theorem slice_diff (x:Slice3) : HasFDerivAt slice sliceL x := by
  exact sliceL.hasFDerivAt.const_add _
theorem slice_analytic : AnalyticAt ℝ slice 0 := analyticAt_const.fun_add (sliceL.analyticAt 0)
def gradient (h:Slice3→ℝ) (i:Fin 3) := fderiv ℝ h 0 (basisVec i)
theorem slice_wall_gradient (H:Target→ℝ) (a:AnalyticAt ℝ H (targetOf baseR)) :
  gradient (H ∘ slice) = targetWallGrad H := by
  funext q
  change fderiv ℝ (H ∘ slice) 0 (basisVec q) = _
  rw [fderiv_comp _ (by rw [slice_start];exact a.differentiableAt) (slice_diff _).differentiableAt,slice_start,(slice_diff _).fderiv]
  exact congrArg _ (sliceL_axis q)
theorem sliced_germs : ∃ (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (U:Fin 35→Set Raw45) (h:Fin 35→Slice3→ℝ),
    StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧
    (∀ i,StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) ∧
    (∀ t,IsOpen (U t) ∧ baseR∈U t ∧ h t 0=0 ∧ AnalyticAt ℝ (h t) 0) ∧
    (∀ t, ∀ᶠ x in 𝓝 (0:Slice3), slice x∈jointImage u (labels3 t) (U t) ↔ h t x=0) ∧
    rankPattern (fun t => gradient (h t)) := by
  obtain ⟨f,u,U,H,fm,fr,hb,ac,eq,pat⟩:=germ_rank_35
  have ht:Tendsto slice (𝓝 (0:Slice3)) (𝓝 (targetOf baseR)) := by
    rw [←slice_start];exact (slice_diff 0).continuousAt.tendsto
  refine ⟨f,u,U,(fun t => H t ∘ slice),fm,fr,hb,?_,(fun t=>ht.eventually (eq t)),?_⟩
  · intro t
    obtain ⟨op,mem,z,ha⟩:=ac t
    have ha':AnalyticAt ℝ (H t) (slice 0) := slice_start ▸ ha
    exact ⟨op,mem,by simpa [slice_start] using z,ha'.comp slice_analytic⟩
  · simp_rw [fun t=>slice_wall_gradient (H t) (ac t).2.2.2];exact pat
#print axioms sliced_germs
end
end Chapter10.WeakJacobian.Paper.Pert

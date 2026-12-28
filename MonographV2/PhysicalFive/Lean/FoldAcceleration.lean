import RayJet

/-! Restriction of the second Fréchet derivative to an affine line. -/
namespace MF25.RayJet
open StructureCompetition.Transition45 Filter Topology Set
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5600

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem analytic_line (x k : X) : AnalyticAt ℝ (fun t : ℝ => x+t • k) 0 :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem line_deriv (x k : X) (t : ℝ) : HasDerivAt (fun s : ℝ => x+s • k) k t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const k).const_add x

variable [CompleteSpace X] [CompleteSpace Y]
theorem line_acc {F : X → Y} {x : X} (k : X) (hf : AnalyticAt ℝ F x) :
    acc (fun t : ℝ => F (x+t • k)) = quad F x k := by
  let Z := fun t : ℝ => x + t • k
  have z0 : Z 0 = x := by simp [Z]
  have hz : AnalyticAt ℝ F (Z 0) := z0.symm ▸ hf
  have e : deriv Z = fun _ => k := funext fun t => (line_deriv x k t).deriv
  change acc (F ∘ Z) = _
  unfold acc quad
  rw [chain_two (analytic_line x k) hz,e,(hasDerivAt_const _ _).deriv]
  simp

omit [CompleteSpace X] in
theorem acc_affine {g : ℝ → Y} (hg : AnalyticAt ℝ g 0) (N : Y →L[ℝ] ℝ) (c : Y) :
    acc (fun t => N (g t-c)) = N (acc g) := by
  have e : deriv (fun t => N (g t-c)) =ᶠ[𝓝 (0:ℝ)] N ∘ deriv g := by
    filter_upwards [hg.eventually_analyticAt] with t ht
    exact (N.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt.hasDerivAt.sub_const c)).deriv
  unfold acc
  rw [e.deriv_eq,(N.hasFDerivAt.comp_hasDerivAt _ hg.deriv.differentiableAt.hasDerivAt).deriv,
    map_smul]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × X → Y} {p : P} {x : X}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem analytic_reorder (A : X ≃L[ℝ] Track × ℝ) (B : Y ≃L[ℝ] Track × ℝ)
    (h : AnalyticAt ℝ F (p,x)) :
    AnalyticAt ℝ (reorder A B F) (p,A x) := by
  have e : AnalyticAt ℝ (fun z : P × (Track × ℝ) => (z.1,A.symm z.2)) (p,A x) :=
    analyticAt_fst.prod ((A.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_snd)
  exact (B.toContinuousLinearMap.analyticAt _).comp (h.comp_of_eq e (by simp))

omit [CompleteSpace X] [CompleteSpace Y] in
theorem reorder_derivative (A : X ≃L[ℝ] Track × ℝ) (B : Y ≃L[ℝ] Track × ℝ)
    (h : AnalyticAt ℝ F (p,x)) (q : P) (u : Track × ℝ) :
    fderiv ℝ (reorder A B F) (p,A x) (q,u) = B (fderiv ℝ F (p,x) (q,A.symm u)) := by
  have i := hasFDerivAt_id (𝕜:=ℝ) (p,A x)
  have e := i.fst.prodMk (A.symm.toContinuousLinearMap.hasFDerivAt.comp _ i.snd)
  have hp : HasFDerivAt F (fderiv ℝ F (p,x)) (p,A.symm (A x)) := by
    rw [A.symm_apply_apply]
    exact h.differentiableAt.hasFDerivAt
  have d := hp.comp (p,A x) e
  have b := B.toContinuousLinearMap.hasFDerivAt.comp _ d
  exact congrArg (fun g : (P × Track × ℝ) →L[ℝ] Track × ℝ => g (q,u)) b.fderiv

#print axioms line_acc
#print axioms acc_affine
#print axioms analytic_reorder
#print axioms reorder_derivative
end
end MF25.RayJet

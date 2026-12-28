import LongitudeWall
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
noncomputable section
open Classical
theorem unit_circle_compact : IsCompact (circleSet 1) := by
  apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset
  · exact isClosed_eq (by unfold radius2;fun_prop) continuous_const
  · intro z hz
    rw[Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    change z.1^2+z.2^2=1^2 at hz
    have a:|z.1|≤|(1:ℝ)|:=sq_le_sq.mp (by linarith[sq_nonneg z.2])
    have b:|z.2|≤|(1:ℝ)|:=sq_le_sq.mp (by linarith[sq_nonneg z.1])
    simpa using And.intro a b
def wallSlope (A B:Plane→ℝ) (p:ℝ×Plane):ℝ := p.2.1*A (p.1•p.2) + p.2.2*B (p.1•p.2)
def wallScale (A B:Plane→ℝ) (p:ℝ×Plane):ℝ := Real.sqrt (1+(wallSlope A B p)^2)
def wallRad (A B:Plane→ℝ) (p:ℝ×Plane):ℝ := p.1*wallScale A B p
theorem wallScale_pos (A B:Plane→ℝ) (p:ℝ×Plane):0<wallScale A B p:=Real.sqrt_pos.mpr (by positivity)
theorem wallScale_ge_one (A B:Plane→ℝ) (p:ℝ×Plane):1≤wallScale A B p:=by
  have sq:=Real.sq_sqrt (show 0≤1+(wallSlope A B p)^2 by positivity)
  dsimp [wallScale];nlinarith [Real.sqrt_nonneg (1+(wallSlope A B p)^2),sq_nonneg (wallSlope A B p)]
theorem wallSlope_analytic (A B:Plane→ℝ) (aA:AnalyticAt ℝ A 0) (aB:AnalyticAt ℝ B 0) (z:Plane):
    AnalyticAt ℝ (wallSlope A B) (0,z) := by
  have sm:AnalyticAt ℝ (fun p:ℝ×Plane=>p.1•p.2) (0,z):=analyticAt_fst.fun_smul analyticAt_snd
  have a':AnalyticAt ℝ (fun p:ℝ×Plane=>A (p.1•p.2)) (0,z):=(show AnalyticAt ℝ A ((0:ℝ)•z) by simpa using aA).fun_comp (f := fun p:ℝ×Plane=>p.1•p.2) sm
  have b':AnalyticAt ℝ (fun p:ℝ×Plane=>B (p.1•p.2)) (0,z):=(show AnalyticAt ℝ B ((0:ℝ)•z) by simpa using aB).fun_comp (f := fun p:ℝ×Plane=>p.1•p.2) sm
  exact ((analyticAt_fst.fun_comp analyticAt_snd).fun_mul a').fun_add ((analyticAt_snd.fun_comp analyticAt_snd).fun_mul b')
theorem wallScale_analytic (A B:Plane→ℝ) (aA:AnalyticAt ℝ A 0) (aB:AnalyticAt ℝ B 0) (z:Plane):
    AnalyticAt ℝ (wallScale A B) (0,z) := by
  have a:=wallSlope_analytic A B aA aB z
  have qa : AnalyticAt ℝ (fun p:ℝ×Plane=>1+(wallSlope A B p)^2) (0,z) := analyticAt_const.fun_add (a.fun_pow 2)
  exact ((Real.contDiffAt_sqrt (show 1+(wallSlope A B (0,z))^2≠0 by positivity)).analyticAt).fun_comp (f :=fun p:ℝ×Plane=>1+(wallSlope A B p)^2) qa
theorem wallRad_partial (R:ℝ×Plane→ℝ) (p:ℝ×Plane) (d:DifferentiableAt ℝ R p):
    deriv (fun t:ℝ=>R (t,p.2)) p.1=fderiv ℝ R p (1,0):= by
  exact (d.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
theorem wallRad_positive_germ (A B:Plane→ℝ) (aA:AnalyticAt ℝ A 0) (aB:AnalyticAt ℝ B 0):
    ∀ᶠ t in 𝓝 (0:ℝ),∀ z∈circleSet 1,ContinuousAt (wallRad A B) (t,z) ∧
      0<deriv (fun w:ℝ=>wallRad A B (w,z)) t ∧ ContinuousAt (wallSlope A B) (t,z) := by
  apply unit_circle_compact.eventually_forall_of_forall_eventually
  intro z _
  let R:=wallRad A B
  have sa:=wallScale_analytic A B aA aB z
  have ra:AnalyticAt ℝ R (0,z):=analyticAt_fst.fun_mul sa
  have ds:=sa.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z))
  have d0 : deriv (fun t=>R (t,z)) 0=wallScale A B (0,z):=by
    simpa [R,wallRad,Function.comp_def,Pi.mul_def] using ((hasDerivAt_id' (0:ℝ)).mul ds).deriv
  have positive : 0<fderiv ℝ R (0,z) (1,0):=by rw[←wallRad_partial _ _ ra.differentiableAt,d0];exact wallScale_pos _ _ _
  have cont:ContinuousAt (fun p:ℝ×Plane=>fderiv ℝ R p (1,0)) (0,z):=ra.fderiv.continuousAt.clm_apply continuousAt_const
  filter_upwards [ra.eventually_analyticAt,cont.eventually (eventually_gt_nhds positive),(wallSlope_analytic A B aA aB z).eventually_analyticAt] with p hp hd hs
  exact ⟨hp.continuousAt,(wallRad_partial R p hp.differentiableAt).symm ▸ hd,hs.continuousAt⟩
#print axioms wallRad_positive_germ
end
end Chapter10.WeakJacobian.Paper.Pert

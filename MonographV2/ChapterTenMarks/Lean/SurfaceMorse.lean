import SurfaceFactor
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Module
noncomputable section
def radius2 (x:Plane):ℝ := x.1^2+x.2^2
theorem scalar_form (a b:Plane→ℝ) (aa:AnalyticAt ℝ a 0) (ab:AnalyticAt ℝ b 0) :
    HasFDerivAt (fun z:Plane =>z.1*a z+z.2*b z)
      ((a 0) • ContinuousLinearMap.fst ℝ ℝ ℝ+(b 0) •ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
  have d:= (hasFDerivAt_fst.mul aa.differentiableAt.hasFDerivAt).add (hasFDerivAt_snd.mul ab.differentiableAt.hasFDerivAt)
  simpa only [Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add] using! d
theorem surface_radial_chart (g:Plane→Slice3) (ag:AnalyticAt ℝ g 0) (gz:g 0=0)
    (dg:Function.Injective (fderiv ℝ g 0)):
    ∃ C:OpenPartialHomeomorph Plane Plane,(0:Plane)∈C.source ∧ C 0=0 ∧
     AnalyticAt ℝ C 0 ∧ AnalyticAt ℝ C.symm 0 ∧ ∀ᶠ z in 𝓝 (0:Plane), radiusSq (g z)=radius2 (C z) := by
  obtain ⟨A,B,aA,bA,hg⟩:=plane_decompose g ag gz
  have de :=(derivative_of_plane_factors g A B aA bA hg).fderiv
  rw [de] at dg
  have sep (x y:ℝ) (h:x•A 0+y•B 0=0):x=0 ∧ y=0 := by
    have H:(x,y)=(0:Plane):=dg (by rw [map_zero];exact h)
    exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩
  let a (z:Plane):=gram (A z) (A z)
  let b (z:Plane):=gram (A z) (B z)
  let s (z:Plane):=b z / a z
  let D (z:Plane):=B z-s z•A z
  let d (z:Plane):=gram (D z) (D z)
  have a0:0<a 0 := gram_pos _ fun e=>one_ne_zero (sep 1 0 (by simp [e])).1
  have d0:0<d 0 := by
    apply gram_pos;intro ez
    have he:B 0=s 0•A 0:=sub_eq_zero.mp ez
    exact one_ne_zero (sep (-s 0) 1 (by rw [neg_smul,one_smul,←he,neg_add_cancel])).2
  have aa:AnalyticAt ℝ a 0:=gram_analytic A A aA aA
  have ab:AnalyticAt ℝ b 0:=gram_analytic A B aA bA
  have as':AnalyticAt ℝ s 0:=ab.div aa a0.ne'
  have ad:AnalyticAt ℝ D 0:=bA.sub (as'.smul aA)
  have dd:AnalyticAt ℝ d 0:=gram_analytic D D ad ad
  let p(z:Plane):=Real.sqrt (a z)
  let q(z:Plane):=Real.sqrt (d z)
  have ap:AnalyticAt ℝ p 0:=((Real.contDiffAt_sqrt a0.ne').analyticAt).fun_comp aa
  have aq:AnalyticAt ℝ q 0:=((Real.contDiffAt_sqrt d0.ne').analyticAt).fun_comp dd
  let F(z:Plane):Plane := (z.1*p z+z.2*(p z*s z),z.1*0+z.2*q z)
  have af:AnalyticAt ℝ F 0 :=
    ((analyticAt_fst.fun_mul ap).fun_add (analyticAt_snd.fun_mul (ap.fun_mul as'))).prod
     ((analyticAt_fst.fun_mul analyticAt_const).fun_add (analyticAt_snd.fun_mul aq))
  have hP:p 0≠0:=(Real.sqrt_pos.mpr a0).ne'
  have hQ:q 0≠0:=(Real.sqrt_pos.mpr d0).ne'
  have hf:HasFDerivAt F _ 0:=(scalar_form p _ ap (ap.fun_mul as')).prodMk (scalar_form (fun _=>0) q analyticAt_const aq)
  let L:=fderiv ℝ F 0
  have inj:Function.Injective L.toLinearMap := by
    apply (LinearMap.ker_eq_bot.mp _)
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change fderiv ℝ F 0 z=0 at hz
    rw [hf.fderiv] at hz
    have h₂:q 0*z.2=0:=by simpa using congrArg Prod.snd hz
    have z2:= (mul_eq_zero.mp h₂).resolve_left hQ
    have h₁:p 0*z.1=0:=by simpa [z2] using congrArg Prod.fst hz
    exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left hP) z2
  have bij:Function.Bijective L.toLinearMap:=⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  let e:Plane≃L[ℝ]Plane:=(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv
  have eD:fderiv ℝ F 0=(e:Plane→L[ℝ]Plane):=rfl
  have hs:=af.hasStrictFDerivAt
  rw [eD] at hs
  let C:=hs.toOpenPartialHomeomorph F
  have z:F 0=0:= by simp [F]
  refine ⟨C,hs.mem_toOpenPartialHomeomorph_source,z,af,z ▸ C.analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source af eD,?_⟩
  filter_upwards [hg,aa.continuousAt.eventually (eventually_gt_nhds a0),dd.continuousAt.eventually (eventually_gt_nhds d0)] with z gz za zd
  change radiusSq (g z)=(z.1*p z+z.2*(p z*s z))^2+(z.1*0+z.2*q z)^2
  rw [gz,gram_normsum]
  have ap2:(p z)^2=a z:=Real.sq_sqrt za.le
  have dq2:(q z)^2=d z:=Real.sq_sqrt zd.le
  have tz:s z*a z=b z:=div_mul_cancel₀ _ za.ne'
  have dz : d z=gram (B z) (B z)-2*s z*(b z)+(s z)^2*a z:=gram_mixed (A z) (B z) (s z)
  change z.1^2*a z+2*z.1*z.2*(b z)+z.2^2*gram (B z) (B z)=_
  rw [←tz] at dz ⊢
  linear_combination (-(z.1+z.2*s z)^2)*ap2-z.2^2*dq2-z.2^2*dz
#print axioms surface_radial_chart
end
end Chapter10.WeakJacobian.Paper.Pert

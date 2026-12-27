import QuadraticLift
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Topology Filter
noncomputable section
theorem lift_regular (f:E) (x:Q) (hn:f.yy.val 0 x.1≠0) :
 Transition45.Regular (fun s:Q×Q=>f.lift s.1 s.2) ((0,0),x) := by
 let F := fun s:Q×Q=> f.lift s.1 s.2
 let q:Q:=(0,0)
 let g := fun t:Q => (f.val 0 t.1, f.vv.val 0 t.1+t.2*f.yy.val 0 t.1)
 have aa:AnalyticAt ℝ F (q,x):=lift_analytic f _
 have pa := aa.hasStrictFDerivAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) q x)
 have ee : F ∘ (fun t:Q=>(q,t))=g:=funext (fun t=>dual_lift t f)
 rw [ee] at pa
 let h₁:= (deriv_val f 0 x.1).hasFDerivAt.comp x (hasFDerivAt_fst (𝕜:=ℝ) (p:=x))
 let h₂:= (deriv_val f.vv 0 x.1).hasFDerivAt.comp x (hasFDerivAt_fst (𝕜:=ℝ) (p:=x))
 let h₃:= (deriv_val f.yy 0 x.1).hasFDerivAt.comp x (hasFDerivAt_fst (𝕜:=ℝ) (p:=x))
 have hS:= h₁.prodMk (h₂.add ((hasFDerivAt_snd (𝕜:=ℝ) (p:=x)).mul h₃))
 let D:=fderiv ℝ g x
 have hEq (u:Q) : D u=(u.1 * f.yy.val 0 x.1, u.1*f.vv.yy.val 0 x.1 +
  x.2*(u.1*f.yy.yy.val 0 x.1) + f.yy.val 0 x.1*u.2) := by
   unfold D
   rw [show fderiv ℝ g x = _ from hS.fderiv]
   apply Prod.ext
   · rfl
   · change u.1*f.vv.yy.val 0 x.1+(x.2*(u.1*f.yy.yy.val 0 x.1)+f.yy.val 0 x.1*u.2)=_
     ring
 have inj : Function.Injective D := by
   intro u v huv
   rw [hEq,hEq] at huv
   have h1:=congrArg Prod.fst huv
   have h2:=congrArg Prod.snd huv
   dsimp only at h1 h2
   have h : u.1=v.1 := (mul_left_inj' hn).mp h1
   rw [h] at h2
   apply Prod.ext h
   apply (mul_right_inj' hn).mp
   linarith
 let E := (D.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
 have he : E.toContinuousLinearMap=D := by apply ContinuousLinearMap.ext; intro z; rfl
 unfold Transition45.Regular
 change (fderiv ℝ F (q,x) ∘L ContinuousLinearMap.inr ℝ Q Q).IsInvertible
 rw [pa.unique pa.differentiableAt.hasFDerivAt]
 change D.IsInvertible
 rw [←he]
 exact ⟨E,rfl⟩

/-- Over every nearby real quadratic, even one without real roots, there is
a locally unique analytic pair of coefficients lifting the simple lower root. -/
theorem analytic_two_root (f:E) {y:ℝ} (hz:f.val 0 y=0) (hn:f.yy.val 0 y≠0):
 let x:Q := (y,-f.vv.val 0 y/f.yy.val 0 y)
 ∃ u:Q→Q, AnalyticAt ℝ u (0,0) ∧ Transition45.Branch (fun s:Q×Q=>f.lift s.1 s.2) (0,0) (0,0) x u ∧
  ∀ᶠ p in 𝓝 ((0,0):Q),∀ t:ℝ,t^2=p.1*t-p.2 →f.val t (evalRoot t (u p))=0 := by
 dsimp only
 let x:Q := (y,-f.vv.val 0 y/f.yy.val 0 y)
 have h0:f.lift (0,0) x=(0,0) := by rw [dual_lift];apply Prod.ext;exact hz;dsimp [x];field_simp;ring
 obtain ⟨u,ua,ub⟩:=Transition45.analytic_branch (lift_analytic f ((0,0),x)) (lift_regular f x hn) h0
 refine ⟨u,ua,ub,?_⟩
 filter_upwards [ub.solves] with p h t ht
 rw [←eval_lift _ _ _ ht _,h];simp [evalRoot]
#print axioms analytic_two_root
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot

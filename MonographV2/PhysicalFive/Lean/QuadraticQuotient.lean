import QuadraticPhysical
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Topology Filter
noncomputable section
attribute [local fun_prop] analyticAt_fst analyticAt_snd
def qNorm (p a:Q) := a.1^2 + p.1*a.1*a.2+p.2*a.2^2
def qInv (p a:Q) : Q := ((a.1+p.1*a.2)/qNorm p a,-a.2/qNorm p a)
theorem eval_qm {p:Q} {t:ℝ} (ht:t^2=p.1*t-p.2) (a b:Q) :
 evalRoot t (qm p a b)=evalRoot t a*evalRoot t b := by
 unfold qm evalRoot;dsimp only;linear_combination -a.2*b.2*ht
theorem eval_qInv {p:Q} {t:ℝ} (ht:t^2=p.1*t-p.2) (a:Q) (hn:qNorm p a≠0):
 evalRoot t a≠0 ∧ evalRoot t (qInv p a)=(evalRoot t a)⁻¹ := by
 have h : evalRoot t a*evalRoot t (qInv p a)=1 := by
  unfold qInv evalRoot;dsimp only;field_simp [hn];unfold qNorm;linear_combination -a.2^2*ht
 have h0:evalRoot t a≠0:=by intro hh;rw [hh,zero_mul] at h;exact zero_ne_one h
 refine ⟨h0,?_⟩
 apply (mul_right_inj' h0).mp
 rw [h,mul_inv_cancel₀ h0]

def quotLift (N D:E) (u:Q→Q) (p:Q) := qm p (N.lift p (u p)) (qInv p (D.lift p (u p)))
theorem quotient_analytic (N D:E) {u:Q→Q} (ua:AnalyticAt ℝ u (0,0)) (hd:D.val 0 (u (0,0)).1≠0) :
 AnalyticAt ℝ (quotLift N D u) (0,0) ∧
 ∀ᶠ p in 𝓝 ((0,0):Q),∀t:ℝ,t^2=p.1*t-p.2 →
   D.val t (evalRoot t (u p))≠0 ∧
   evalRoot t (quotLift N D u p)=N.val t (evalRoot t (u p))/D.val t (evalRoot t (u p)) := by
 let o:Q:=(0,0)
 have aN := (lift_analytic N (o,u o)).comp (f:=fun p:Q=>(p,u p)) (analyticAt_id.prod ua)
 have aD := (lift_analytic D (o,u o)).comp (f:=fun p:Q=>(p,u p)) (analyticAt_id.prod ua)
 have n1 : AnalyticAt ℝ (fun p : Q => (N.lift p (u p)).1) o := analyticAt_fst.comp aN
 have n2 : AnalyticAt ℝ (fun p : Q => (N.lift p (u p)).2) o := analyticAt_snd.comp aN
 have d1 : AnalyticAt ℝ (fun p : Q => (D.lift p (u p)).1) o := analyticAt_fst.comp aD
 have d2 : AnalyticAt ℝ (fun p : Q => (D.lift p (u p)).2) o := analyticAt_snd.comp aD
 have dn : AnalyticAt ℝ (fun p:Q=>qNorm p (D.lift p (u p))) o := by unfold qNorm;fun_prop (disch:=assumption)
 have nz : qNorm o (D.lift o (u o))≠0 := by unfold o qNorm;rw [dual_lift];simpa using pow_ne_zero 2 hd
 constructor
 · unfold quotLift qm qInv;dsimp only;fun_prop (disch:=assumption)
 · filter_upwards [dn.continuousAt.eventually_ne nz] with p hn t ht
   obtain ⟨hd,hi⟩:=eval_qInv ht (D.lift p (u p)) hn
   rw [eval_lift _ _ _ ht _] at hd hi
   refine ⟨hd,?_⟩
   rw [quotLift,eval_qm ht,hi,eval_lift _ _ _ ht _,div_eq_mul_inv]
#print axioms quotient_analytic
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot

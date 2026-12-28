import SurfaceCircles
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
noncomputable section
open Classical
def srU (t:ℝ):ℝ:=(t^2-1)/(t^2+1)
def srV (t:ℝ):ℝ:=2*t/(t^2+1)
theorem srUnit (t:ℝ):srU t^2+srV t^2=1:=by
  have d:0<t^2+1:=by positivity
  dsimp [srU,srV];field_simp;ring
theorem srParam (t:ℝ):srV t/(1-srU t)=t ∧ 1-srU t≠0:=by
  have d:0<t^2+1:=by positivity
  have e:1-srU t=2/(t^2+1):=by dsimp [srU];field_simp;ring
  rw [e];dsimp [srV];constructor
  · field_simp
  · positivity
theorem srRecover {u v:ℝ} (h:u^2+v^2=1) (ne:1-u≠0) :
    srU (v/(1-u))=u ∧ srV (v/(1-u))=v :=by
  let t:=v/(1-u)
  have z: t*(1-u)=v:=by simp [t,div_mul_cancel₀ _ ne]
  have e:(t^2+1)*(1-u)=2:=by
    apply (mul_right_inj' ne).mp
    linear_combination (t*(1-u)+v)*z + h
  have d:0<t^2+1:=by positivity
  change srU t=u ∧ srV t=v
  constructor
  · apply (div_eq_iff d.ne').mpr
    linarith
  · apply (div_eq_iff d.ne').mpr
    linear_combination (t^2+1)*z-t*e
theorem punctured_circle_equiv (r:ℝ) (hr:0<r) (p:circleSet r) :
    Nonempty ({q:circleSet r // q≠p} ≃ₜ ℝ) :=by
  let a:=p.val.1
  let b:=p.val.2
  have ab:a^2+b^2=r^2:=p.property
  have n:r^2≠0:=pow_ne_zero _ hr.ne'
  let u (q:Plane):ℝ:=(a*q.1+b*q.2)/r^2
  let v (q:Plane):ℝ:=(a*q.2-b*q.1)/r^2
  have unit (q:circleSet r):u q.val^2+v q.val^2=1:=by
    have hq:q.val.1^2+q.val.2^2=r^2:=q.property
    dsimp [u,v];field_simp
    linear_combination (q.val.1^2+q.val.2^2)*ab+r^2*hq
  have back (q:Plane):a*u q-b*v q=q.1 ∧ b*u q+a*v q=q.2:=by
    dsimp [u,v];constructor <;> field_simp
    · linear_combination q.1*ab
    · linear_combination q.2*ab
  have neq (q:{q:circleSet r // q≠p}):1-u q.val.val≠0:=by
    intro e
    have eu:u q.val.val=1:=by linarith
    have un:=unit q.val
    rw [eu] at un
    have ev:v q.val.val=0:=by nlinarith [sq_nonneg (v q.val.val)]
    obtain ⟨e1,e2⟩:=back q.val.val
    rw [eu,ev] at e1 e2
    apply q.property;apply Subtype.ext;apply Prod.ext
    · change q.val.val.1=a;linarith
    · change q.val.val.2=b;linarith
  let F (t:ℝ):Plane:=(a*srU t-b*srV t,b*srU t+a*srV t)
  have Fmem (t:ℝ):F t∈circleSet r:=by
    change (a*srU t-b*srV t)^2+(b*srU t+a*srV t)^2=r^2
    linear_combination (srU t^2+srV t^2)*ab+r^2*srUnit t
  have rot (t:ℝ):u (F t)=srU t ∧ v (F t)=srV t:=by
    dsimp [u,v,F];constructor <;> apply (div_eq_iff n).mpr
    · linear_combination srU t*ab
    · linear_combination srV t*ab
  have Fne(t:ℝ):(⟨F t,Fmem t⟩:circleSet r)≠p:=by
    intro hp
    have e:F t=p.val:=congrArg Subtype.val hp
    have e1: u p.val=1:=by change (a*a+b*b)/r^2=1;apply (div_eq_iff n).mpr;linarith only [ab,sq a,sq b]
    exact (srParam t).2 (by rw [←(rot t).1,e,e1];ring)
  let φ (q:{q:circleSet r // q≠p}):ℝ:=v q.val.val/(1-u q.val.val)
  let ψ (t:ℝ):{q:circleSet r // q≠p}:=⟨⟨F t,Fmem t⟩,Fne t⟩
  have cu:Continuous u:= by dsimp [u];fun_prop
  have cv:Continuous v:= by dsimp [v];fun_prop
  have cU:Continuous srU:=by unfold srU;fun_prop (disch:=intro;positivity)
  have cV:Continuous srV:=by unfold srV;fun_prop (disch:=intro;positivity)
  have cF:Continuous F:=by dsimp [F];fun_prop
  refine ⟨⟨⟨φ,ψ,?_,?_⟩,?_,?_⟩⟩
  · intro q
    obtain ⟨U,V⟩:=srRecover (unit q.val) (neq q)
    apply Subtype.ext;apply Subtype.ext;apply Prod.ext
    · change a*srU (v q.val.val/(1-u q.val.val))-b*srV (v q.val.val/(1-u q.val.val))=q.val.val.1
      rw [U,V];exact (back q.val.val).1
    · change b*srU (v q.val.val/(1-u q.val.val))+a*srV (v q.val.val/(1-u q.val.val))=q.val.val.2
      rw [U,V];exact (back q.val.val).2
  · intro t;change v (F t)/(1-u (F t))=t;rw [(rot t).1,(rot t).2];exact (srParam t).1
  · exact (cv.comp (continuous_subtypeVal.comp continuous_subtypeVal)).div
      (continuous_const.sub (cu.comp (continuous_subtypeVal.comp continuous_subtypeVal))) neq
  · exact (cF.subtype_mk _).subtype_mk _
#print axioms punctured_circle_equiv
end
end Chapter10.WeakJacobian.Paper.Pert

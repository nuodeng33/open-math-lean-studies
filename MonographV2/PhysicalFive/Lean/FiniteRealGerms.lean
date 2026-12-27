import FiniteRowCert
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology
attribute [local fun_prop] analyticAt_fst analyticAt_snd
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private def Ffin (p : ℝ × ℝ) : ℝ := finiteRowP p.2 p.1
private theorem Ffin_analytic (v y : ℝ) : AnalyticAt ℝ Ffin (v,y) := by
 unfold Ffin finiteRowP;fun_prop
private theorem Ffin_regular {v y : ℝ} (hn : finiteRowDY y v≠0) :
 Transition45.Regular Ffin (v,y) := by
 have h := (Ffin_analytic v y).hasStrictFDerivAt.hasFDerivAt
 have pa := h.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) v y)
 have e : Ffin ∘ (fun b : ℝ => (v,b)) = fun b : ℝ => finiteRowP b v := rfl
 rw [e] at pa
 unfold Transition45.Regular
 rw [pa.unique (finiteRow_deriv y v).hasFDerivAt]
 refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (finiteRowDY y v) hn).toContinuousLinearEquiv,?_⟩
 apply ContinuousLinearMap.ext
 intro z;change finiteRowDY y v*z = z*finiteRowDY y v;ring

theorem finite_start {y v : ℝ} (hy : y∈Ioo lo hi) (hp : Phi y=0) (hv : v≠0)
 (he : finiteTest y v⁻¹=0) :
 reciprocalRows v (y-tangentSlope y*v) (upperArm v (y-tangentSlope y*v))=(0,0) := by
 let z := (tangentSlope y*v-q0 y v⁻¹/q1 y v⁻¹)/v
 have eqn : y-tangentSlope y*v+v*z = y-q0 y v⁻¹/q1 y v⁻¹ := by
   unfold z
   rw [show v*((tangentSlope y*v-q0 y v⁻¹/q1 y v⁻¹)/v)=tangentSlope y*v-q0 y v⁻¹/q1 y v⁻¹ by field_simp]
   ring
 have hr := (reciprocal_all hy hp v z).mpr (Or.inr ⟨hv,he,eqn⟩)
 have hz := upperArm_unique (upperDen_guard hy (Or.inr he)) (congrArg Prod.snd hr)
 rw [←hz];exact hr

/-- All three nonzero finite branches of the original two lower rows extend as
locally unique analytic real solutions. No discriminant or Jacobian premise is
inserted: their nonvanishing follows from the exact Bézout certificate. -/
theorem true_finite_lower_germ {y v : ℝ} (hy : y∈Ioo lo hi) (hp : Phi y=0)
 (hv : v≠0) (he : finiteTest y v⁻¹=0) :
 ∃ Y Z : ℝ → ℝ, Y v=y-tangentSlope y*v ∧ Z v=upperArm v (y-tangentSlope y*v) ∧
 AnalyticAt ℝ Y v ∧ AnalyticAt ℝ Z v ∧
 (∀ᶠ t in 𝓝 v, reciprocalRows t (Y t) (Z t)=(0,0)) ∧
 (∀ᶠ p in 𝓝 (v,y-tangentSlope y*v), ∀ z, reciprocalRows p.1 p.2 z=(0,0) → Y p.1=p.2 ∧ Z p.1=z) := by
 let y0:=y-tangentSlope y*v
 have dh : upperDen v y0≠0 := upperDen_guard hy (Or.inr he)
 have ini := finite_start hy hp hv he
 have hF := finiteRow_cleared v y0 dh
 change reciprocalRows v y0 (upperArm v y0)=(0,0) at ini
 rw [ini] at hF
 have h0 : Ffin (v,y0)=0 := by simp [Ffin] at *;exact hF.symm
 obtain ⟨Y,ay,hb⟩:=Transition45.analytic_branch (Ffin_analytic v y0) (Ffin_regular (finiteRow_regular hy hp hv he)) h0
 let Z := fun t : ℝ => upperArm t (Y t)
 have da : AnalyticAt ℝ (fun p : ℝ × ℝ => upperDen p.1 p.2) (v,y0) := by unfold upperDen;fun_prop
 have oa : AnalyticAt ℝ (fun p : ℝ × ℝ => upperOff p.1 p.2) (v,y0) := by unfold upperOff;fun_prop
 have ua : AnalyticAt ℝ (fun p : ℝ × ℝ => upperArm p.1 p.2) (v,y0) := oa.neg.div da dh
 have ao : AnalyticAt ℝ Z v := by
   have pair : AnalyticAt ℝ (fun t : ℝ => (t,Y t)) v := analyticAt_id.prod ay
   apply AnalyticAt.comp (g:=fun p : ℝ × ℝ => upperArm p.1 p.2) _ pair
   simpa [hb.start] using ua
 have near := da.continuousAt.eventually_ne dh
 refine ⟨Y,Z,hb.start,by change upperArm v (Y v)=_;rw [hb.start],ay,ao,?_,?_⟩
 · filter_upwards [hb.solves,hb.graph.eventually near] with t ht hn
   apply Prod.ext
   · have eqn := finiteRow_cleared t (Y t) hn
     rw [show finiteRowP (Y t) t=0 from ht] at eqn
     exact (mul_eq_zero.mp eqn).resolve_right (pow_ne_zero 2 hn)
   · rw [upper_row_linear]
     change (-11/183184128)*(upperDen t (Y t)*(-upperOff t (Y t)/upperDen t (Y t))+upperOff t (Y t))=0
     field_simp;ring
 · filter_upwards [hb.unique,near] with p hu hn
   intro z hr
   have hz := upperArm_unique hn (congrArg Prod.snd hr)
   have hF := finiteRow_cleared p.1 p.2 hn
   rw [←hz,hr] at hF
   have h := hu (show Ffin p=0 by simpa [Ffin] using hF.symm)
   exact ⟨h,by change upperArm p.1 (Y p.1)=z;rw [h,hz]⟩
#print axioms true_finite_lower_germ
end
end StructureCompetition.Physical45.CompensationRoots

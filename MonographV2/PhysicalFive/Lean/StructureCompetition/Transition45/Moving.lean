module

public import StructureCompetition.Transition45.RegularList

/-! Vary target and table entries independently. The Jacobian is the original Jacobian in the unknowns. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {p : P} {a : X} {f : P × X → Y} {y : Y}

def residual (f : P × X → Y) (z : (P × Y) × X) := f (z.1.1,z.2)-z.1.2

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] in
theorem residual_analytic (ha : AnalyticAt ℝ f (p,a)) (y : Y) :
    AnalyticAt ℝ (residual f) ((p,y),a) :=
  by
    have t : AnalyticAt ℝ (fun z : (P × Y) × X => (z.1.1,z.2)) ((p,y),a) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    exact (ha.comp (f := fun z : (P × Y) × X => (z.1.1,z.2)) (x := ((p,y),a)) t).sub
      (analyticAt_snd.comp analyticAt_fst)

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem residual_iff (f : P × X → Y) :
    residual f ((p,y),a) = 0 ↔ f (p,a) = y := sub_eq_zero

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] in
theorem partial_at (ha : AnalyticAt ℝ f (p,a)) :
    fderiv ℝ (fun x => f (p,x)) a = fderiv ℝ f (p,a) ∘L .inr ℝ P X := by
  have hd : HasFDerivAt (fun x : X => (p,x)) (.inr ℝ P X) a :=
    (hasFDerivAt_const p a).prodMk (hasFDerivAt_id _)
  exact (ha.hasStrictFDerivAt.hasFDerivAt.comp a hd).fderiv

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] in
theorem residual_regular (ha : AnalyticAt ℝ f (p,a)) :
    Regular (residual f) ((p,y),a) ↔ Regular f (p,a) := by
  unfold Regular
  rw [← partial_at (residual_analytic ha y),← partial_at ha]
  simp only [residual,fderiv_sub_const]

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem residual_fiber {K : Set X} :
    fiber K (residual f) 0 (p,y) = fiber K f y p := by
  ext a
  simp only [fiber,mem_ofPred,residual_iff]

end
end StructureCompetition.Transition45

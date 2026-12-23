module

public import StructureCompetition.Transition45.MixedTest

/-! A regular point and the derivative of its continuation computed from the original derivative blocks. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : P} {a : X} {F : P × X → Y} {w : P → ℝ}
    {A : X ≃L[ℝ] Track × ℝ} {B : Y ≃L[ℝ] Track × ℝ}
    {s : Bool → P → Track × ℝ}

structure RegularTest (F : P × X → Y) (p : P) (x : X) : Prop where
  zero : F (p,x) = 0
  analytic : AnalyticAt ℝ F (p,x)
  regular : Regular F (p,x)

def motion (F : P × X → Y) (p : P) (x : X) (v : P) :=
  (fderiv ℝ F (p,x) ∘L ContinuousLinearMap.inr ℝ P X).inverse
    (-fderiv ℝ F (p,x) (v,0))

theorem RegularTest.inverse [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    (h : RegularTest F p a) : ∃ r, AnalyticAt ℝ r p ∧ Branch F 0 p a r :=
  analytic_branch h.analytic h.regular h.zero

theorem RegularTest.speed (h : RegularTest F p a) {r : P → X}
    (hr : AnalyticAt ℝ r p) (hb : Branch F 0 p a r) (v : P) :
    fderiv ℝ r p v = motion F p a v := by
  have hd := hb.derivative h.analytic hr v
  have sum (w : X) : (v,w) = (v,0)+(0,w) := by simp
  rw [sum,map_add] at hd
  symm
  apply (ContinuousLinearMap.IsInvertible.inverse_apply_eq h.regular).mpr
  exact (eq_neg_of_add_eq_zero_right hd).symm

end
end StructureCompetition.Transition45

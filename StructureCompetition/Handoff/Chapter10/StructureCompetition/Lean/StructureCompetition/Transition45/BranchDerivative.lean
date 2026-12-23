module

public import StructureCompetition.Transition45.Displacement

/-! A regular implicit branch has zero first variation in any direction that does not move its equations to first order. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {p : P} {a : X} {F : P × X → Y} {s : P → X} {b : P × Y → X} {y : Y}

theorem Branch.derivative (h : Branch F y p a s) (ha : AnalyticAt ℝ F (p,a))
    (hb : AnalyticAt ℝ s p) (u : P) :
    fderiv ℝ F (p,a) (u,fderiv ℝ s p u) = 0 := by
  have hd : HasFDerivAt F (fderiv ℝ F (p,a)) (p,s p) := by
    rw [h.start];exact ha.hasStrictFDerivAt.hasFDerivAt
  have hi := hd.comp (f := fun q => (q,s q)) p
    ((hasFDerivAt_id _).prodMk hb.hasStrictFDerivAt.hasFDerivAt)
  have zero := hi.unique ((hasFDerivAt_const y p).congr_of_eventuallyEq h.solves)
  exact congrArg (fun L : P →L[ℝ] Y => L u) zero

theorem Branch.stationary (h : Branch F y p a s) (ha : AnalyticAt ℝ F (p,a))
    (hb : AnalyticAt ℝ s p) (hr : Regular F (p,a)) {u : P}
    (hz : fderiv ℝ F (p,a) (u,0) = 0) : fderiv ℝ s p u = 0 := by
  have zero := h.derivative ha hb u
  have sum (v : X) : (u,v) = (u,0)+(0,v) := by simp
  rw [sum,map_add,hz,zero_add] at zero
  exact ContinuousLinearMap.IsInvertible.injective hr (zero.trans (map_zero _).symm)

theorem Branch.target (h : Branch (residual F) 0 (p,y) a b)
    (ha : AnalyticAt ℝ F (p,a)) (hb : AnalyticAt ℝ b (p,y)) (u : Y) :
    fderiv ℝ F (p,a) (0,fderiv ℝ b (p,y) (0,u)) = u := by
  apply section_derivative ha hb h.start
  exact h.solves.mono fun _ eq => (residual_iff _).mp eq

end
end StructureCompetition.Transition45

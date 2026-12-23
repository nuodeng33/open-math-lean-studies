module

public import StructureCompetition.SevenMarks.Target

/-! SEVEN-MARK-BOUND-CHECK. Moving both six-row vectors gives a smooth ordinary target. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable (d : Data)

theorem Data.fit_ordinary (t : Layers) :
    ContDiffAt ℝ 1 (fun s => (d.fit s).ordinary) t := by
  have p : SmoothPrefix t (fun _ => d.P) := by constructor <;> exact contDiffAt_const
  have m : ContDiffAt ℝ 1 (fun s : Layers =>
      d.a.2.1+(1/4 : ℝ) • (d.curve.base-s.1)) t := by fun_prop
  have n : ContDiffAt ℝ 1 (fun s : Layers =>
      d.N+(1/4 : ℝ) • (d.curve.step-s.2)) t := by fun_prop
  have left : SmoothRows t (fun s => (d.fit s).F) := by
    simp only [F,assembly_eq]
    exact p.top.square.add (((const_rows t (d.P.T*d.P.operand (readQuad d.a.1))).add
      (p.rows m)).add (const_rows t (oldValue d.P d.a.2.2)))
  have right : SmoothRows t (fun s => (d.fit s).G) :=
    ((const_rows t (d.P.T*d.P.operand d.w)).add (p.rows n)).add
      (const_rows t (oldValue d.P d.oldG))
  have h : SmoothRows t (fun s => (d.fit s).Y) :=
    (left.mul right).add (const_rows t (oldValue d.P d.oldY))
  exact contDiffAt_pi.mpr (fun i => h i.val)

theorem Data.stationary {f : ℝ → Layers} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (d.fit (f t)).ordinary) 0 0 := by
  have hp := (d.fit_ordinary (f 0)).differentiableAt (by decide)
  simpa only [map_zero,Function.comp_def] using hp.hasFDerivAt.comp_hasDerivAt 0 h

end
end StructureCompetition.SevenMarks

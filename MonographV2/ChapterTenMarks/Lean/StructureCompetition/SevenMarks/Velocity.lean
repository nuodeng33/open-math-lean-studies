module

public import StructureCompetition.SevenMarks.Vanishing

/-! SEVEN-MARK-BOUND-CHECK. Solving the two-position equations preserves zero first variation. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {b c : Bool} {x z : ℝ → Point}

theorem weight_diff (b : Bool) (hx : DifferentiableAt ℝ x 0) :
    DifferentiableAt ℝ (fun t => leftWeight b (x t)) 0 ∧
      DifferentiableAt ℝ (fun t => rightWeight b (x t)) 0 := by
  cases b <;> simp only [leftWeight,rightWeight,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> first | exact hx.fst | exact differentiableAt_const _

theorem solve_stationary (y : Curve) (hx : DifferentiableAt ℝ x 0)
    (hz : DifferentiableAt ℝ z 0) (sep : separation b c (x 0) (z 0) ≠ 0)
    (p : Vanishes (fun t => y.defect b (x t))) (q : Vanishes (fun t => y.defect c (z t))) :
    HasDerivAt (fun t => solveLevels y.axes y.W b c (x t) (z t)) 0 0 := by
  obtain ⟨bx,dx⟩ := weight_diff b hx
  obtain ⟨cz,ez⟩ := weight_diff c hz
  have area : DifferentiableAt ℝ (fun t => separation b c (x t) (z t)) 0 :=
    (bx.mul ez).sub (cz.mul dx)
  have inv : DifferentiableAt ℝ (fun t => (separation b c (x t) (z t))⁻¹) 0 := area.inv sep
  have a := (((p.smul ez).sub (q.smul dx)).smul inv).2
  have d := (((q.smul bx).sub (p.smul cz)).smul inv).2
  refine HasDerivAt.congr_of_eventuallyEq ((a.prodMk d).const_add y.levels) ?_
  filter_upwards [area.continuousAt.eventually_ne sep] with t ht
  exact recover_offset ht y

theorem straight_derivative (x v : Point) : HasDerivAt (straight x v) v 0 := by
  simpa only [one_smul,straight] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

end
end StructureCompetition.SevenMarks

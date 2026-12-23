module

public import StructureCompetition.SevenMarks.Charts

/-! SEVEN-MARK-BOUND-CHECK. The divided equation still gives a genuine position off the reciprocal origin. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

theorem shift_square (s : Axes) (z w : Quad) (t : ℝ) :
    Q s (shift z w t) = Q s z + t • tangent s w z + t^2 • Q s w := by
  funext i
  fin_cases i <;> simp [Q,tangent,cross,rowsVector,polar,shift] <;> ring

theorem separation_ne {b c : Bool} {x z : Point} (h : separation b c x z ≠ 0) :
    position b x ≠ position c z := by
  cases b <;> cases c
  · simp [position,separation,leftWeight,rightWeight,sub_ne_zero] at h ⊢
    exact Ne.symm h
  · by_cases hz : z.1 = 0
    · simp [position,hz]
    simp [position,hz]
    intro eq
    apply h
    simp [separation,leftWeight,rightWeight,eq,hz]
  · by_cases hx : x.1 = 0
    · simp [position,hx]
    simp [position,hx]
    intro eq
    apply h
    simp [separation,leftWeight,rightWeight,←eq,hx]
  simp [separation,leftWeight,rightWeight,sub_ne_zero] at h
  by_cases hx : x.1 = 0 <;> by_cases hz : z.1 = 0 <;>
    simp [position,hx,hz] at h ⊢
  exact h

theorem real_point {y : Curve} {b : Bool} {x : Point}
    (h : y.defect b x = 0) : position b x ∈ y.positions := by
  rw [Curve.defect,sub_eq_zero] at h
  cases b
  · change y.marked x.1
    refine ⟨readQuad x.2,?_⟩
    simp only [incidence,pairEval,leftWeight,rightWeight,Curve.levels,Bool.false_eq_true,
      ↓reduceIte,one_smul] at h
    exact (sub_eq_iff_eq_add.mp h).symm
  by_cases hx : x.1 = 0
  · rw [show position true x = none by simp [position,hx]]
    refine ⟨readQuad x.2,?_⟩
    simpa [incidence,pairEval,leftWeight,rightWeight,Curve.levels,hx,tangent] using h.symm
  rw [show position true x = some x.1⁻¹ by simp [position,hx]]
  refine ⟨shift (readQuad x.2) y.W x.1⁻¹,?_⟩
  rw [shift_square]
  funext i
  have he := congrFun h i
  simp [incidence,pairEval,leftWeight,rightWeight,Curve.levels] at he
  simp only [Curve.atRow,Curve.panel,arcRows,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  linear_combination -x.1 * he

end
end StructureCompetition.SevenMarks

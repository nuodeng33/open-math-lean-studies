module

public import StructureCompetition.SevenMarks.SmoothTarget

/-! SEVEN-MARK-BOUND-CHECK. First-order vertical directions in both ordered charts. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def delta (ρ : ℝ) (d : Quad) : Point := (ρ,quadVector d)

def straight (x v : Point) (t : ℝ) : Point := x+t • v

theorem straight_read (p : Option ℝ) (z d : Quad) (ρ t : ℝ) :
    readQuad (straight (loc (p,z)) (delta ρ d) t).2 = shift z d t := by
  rfl

theorem delta_zero {ρ : ℝ} {d : Quad} (h : delta ρ d = 0) : ρ = 0 ∧ d = origin := by
  have e := congrArg (fun p : Point => readQuad p.2) h
  exact ⟨congrArg Prod.fst h,e⟩

theorem tangent_comm (s : Axes) (w z : Quad) : tangent s w z = tangent s z w := by
  funext i
  fin_cases i <;> simp [tangent,cross,rowsVector,polar] <;> ring

variable {y : Curve} {z d : Quad} {ρ p : ℝ}

theorem finite_path (hv : tangent y.axes z d = ρ • y.velocity p) (t : ℝ) :
    y.defect false (straight (loc (some p,z)) (delta ρ d) t) =
      y.defect false (loc (some p,z)) + t^2 • (Q y.axes d-ρ^2 • Q y.axes y.W) := by
  unfold Curve.defect incidence pairEval
  rw [straight_read,shift_square,tangent_comm _ d,hv]
  funext i
  simp [leftWeight,rightWeight,straight,loc,delta,Curve.levels,Curve.velocity,quad_vector]
  ring

theorem reciprocal_path (hv : tangent y.axes y.W d = ρ • (y.base-Q y.axes z)) (t : ℝ) :
    y.defect true (straight (loc (none,z)) (delta ρ d) t) =
      y.defect true (loc (none,z)) + t^2 • (ρ • tangent y.axes d z) +
        t^3 • (ρ • Q y.axes d) := by
  unfold Curve.defect incidence pairEval
  rw [straight_read,shift_square,shift_tangent,hv]
  funext i
  simp [leftWeight,rightWeight,straight,loc,delta,Curve.levels,quad_vector]
  ring

end
end StructureCompetition.SevenMarks

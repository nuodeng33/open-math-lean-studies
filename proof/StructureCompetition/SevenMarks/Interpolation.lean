module

public import StructureCompetition.SevenMarks.Divided

/-! SEVEN-MARK-BOUND-CHECK. Solve for the two free rows before testing any target coordinates. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def interpolate (b c : Bool) (x z : Point) (p q : Six) : Layers :=
  ((separation b c x z)⁻¹ • (rightWeight c z • p - rightWeight b x • q),
    (separation b c x z)⁻¹ • (leftWeight b x • q - leftWeight c z • p))

def solveLevels (s : Axes) (W : Quad) (b c : Bool) (x z : Point) :=
  interpolate b c x z (incidence s W b x) (incidence s W c z)

variable {b c : Bool} {x z : Point}

theorem interpolate_eval (h : separation b c x z ≠ 0) (p q : Six) :
    pairEval b x (interpolate b c x z p q) = p ∧
    pairEval c z (interpolate b c x z p q) = q := by
  constructor <;> funext i <;>
    simp only [pairEval,interpolate,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;>
    field_simp <;> unfold separation <;> ring

theorem recover_offset (h : separation b c x z ≠ 0) (y : Curve) :
    solveLevels y.axes y.W b c x z = y.levels +
      interpolate b c x z (y.defect b x) (y.defect c z) := by
  apply Prod.ext <;> funext i <;>
    simp only [solveLevels,interpolate,Curve.defect,pairEval,Prod.fst_add,Prod.snd_add,
      Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;>
    field_simp <;> unfold separation <;> ring

theorem recover_center {y : Curve} {m n : Marking} (hm : m ∈ y.markings)
    (hn : n ∈ y.markings) (hd : m.1 ≠ n.1) :
    solveLevels y.axes y.W (side m) (side n) (loc m) (loc n) = y.levels := by
  rw [recover_offset (separate_centers hd),Curve.at_center hm,Curve.at_center hn]
  simp [interpolate]

theorem recover_real (y : Curve) (h : separation b c x z ≠ 0)
    (eq : y.levels = solveLevels y.axes y.W b c x z) :
    position b x ∈ y.positions ∧ position c z ∈ y.positions := by
  obtain ⟨left,right⟩ := interpolate_eval h (incidence y.axes y.W b x) (incidence y.axes y.W c z)
  exact ⟨real_point (by rw [Curve.defect,eq,solveLevels,left,sub_self]),
    real_point (by rw [Curve.defect,eq,solveLevels,right,sub_self])⟩

end
end StructureCompetition.SevenMarks

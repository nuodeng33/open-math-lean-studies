module

public import StructureCompetition.SevenMarks.Interpolation

/-! SEVEN-MARK-BOUND-CHECK. The 33 remaining variables and the 12 independent square rows. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

abbrev Background := (Fin 8 → ℝ) × Four × Three × Six × Six × Six
abbrev Source := Background × Point × Point
abbrev Target := Fin 43 → ℝ

theorem source_dim : finrank ℝ Source = 43 := by
  simp [Source,Background,Point,Four,Three,Six,finrank_prod]

theorem target_dim : finrank ℝ Target = 43 := by
  simp [Target]

def perturb (P : Prefix) (v : Fin 8 → ℝ) : Prefix :=
  ⟨P.d+v 0,P.e+v 1,P.h6+v 2,P.h5+v 3,P.h4+v 4,P.h3+v 5,P.h2+v 6,P.h1+v 7⟩

def Data.move (d : Data) (v : Background) : Data :=
  ⟨perturb d.P v.1,(d.a.1+v.2.1,d.a.2.1,d.a.2.2+v.2.2.2.1),
    d.W+v.2.2.1,d.N,d.oldG+v.2.2.2.2.1,d.oldY+v.2.2.2.2.2⟩

def Data.fit (d : Data) (t : Layers) : Data :=
  ⟨d.P,(d.a.1,d.a.2.1+(1/4 : ℝ) • (d.curve.base-t.1),d.a.2.2),d.W,
    d.N+(1/4 : ℝ) • (d.curve.step-t.2),d.oldG,d.oldY⟩

def Data.ordinary (d : Data) : Target := fun i => d.Y.coeff i

variable (d : Data)

theorem Data.move_zero : d.move 0 = d := by
  simp [move,perturb]

theorem Data.fit_self : d.fit d.curve.levels = d := by
  simp [fit,Curve.levels]

theorem Data.fit_axes (t : Layers) : (d.fit t).curve.axes = d.curve.axes := rfl
theorem Data.fit_W (t : Layers) : (d.fit t).curve.W = d.curve.W := rfl
theorem shift_rows (A : Rows) (v z : Six) (c : ℝ) :
    rowsVector (A.combine (readRows (v+(1/4:ℝ) •
      (rowsVector (A.combine (readRows v) c (-4))-z))) c (-4)) = z := by
  have e (u : Six) : rowsVector (A.combine (readRows u) c (-4)) =
      c • rowsVector A + (-4:ℝ) • u := by
    funext i
    fin_cases i <;> rfl
  rw [e,e]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Data.fit_levels (t : Layers) : (d.fit t).curve.levels = t := by
  apply Prod.ext
  · exact shift_rows (sqRows d.P (readQuad d.a.1)) d.a.2.1 t.1 1
  exact shift_rows (productRows d.P (readQuad d.a.1) d.w) d.N t.2 2

end
end StructureCompetition.SevenMarks

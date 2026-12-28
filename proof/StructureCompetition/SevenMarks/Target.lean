module

public import StructureCompetition.SevenMarks.Background

/-! SEVEN-MARK-BOUND-CHECK. The ordinary centered monic target of the two-position chart. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Data.evaluateChart (d : Data) (b c : Bool) (u : Source) : Data :=
  let a := d.move u.1
  a.fit (solveLevels a.curve.axes a.curve.W b c u.2.1 u.2.2)

def Data.programMap (d : Data) (b c : Bool) (u : Source) : Target :=
  (d.evaluateChart b c u).ordinary

def centerPoint (m n : Marking) : Source := (0,loc m,loc n)

variable {d : Data} {m n : Marking}

theorem Data.chart_center (hm : m ∈ d.curve.markings) (hn : n ∈ d.curve.markings)
    (hd : m.1 ≠ n.1) : d.evaluateChart (side m) (side n) (centerPoint m n) = d := by
  simp only [evaluateChart,centerPoint,move_zero,recover_center hm hn hd,fit_self]

theorem Data.chart_real (d : Data) (b c : Bool) (u : Source)
    (sep : separation b c u.2.1 u.2.2 ≠ 0)
    (hh : (d.move u.1).P.h ≠ 0) :
    ∃ S, Program initial 7 S ∧ (d.evaluateChart b c u).Y ∈ S := by
  let a := d.move u.1
  let f := d.evaluateChart b c u
  have eq : f.curve.levels = solveLevels f.curve.axes f.curve.W b c u.2.1 u.2.2 :=
    a.fit_levels _
  obtain ⟨left,right⟩ := recover_real f.curve sep eq
  rw [← f.position_eq hh] at left right
  exact f.genuine left right (separation_ne sep)

def Data.full (d : Data) (m n : Marking) :=
  m ∈ d.curve.markings ∧ n ∈ d.curve.markings ∧ m.1 ≠ n.1 ∧
  ∃ L : Source →L[ℝ] Target, HasFDerivAt (d.programMap (side m) (side n)) L (centerPoint m n) ∧
    Function.Injective L

end
end StructureCompetition.SevenMarks

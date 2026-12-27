module

public import StructureCompetition.PencilSelection.OddRows

/-!
# The second restriction on the constant term of the quartic

PAIR-OBSTRUCTION.md (5). First divide by the quartic with its
constant term removed, then extract the square root one row at
a time. Although the constant term is unbounded, the equation in
it is exactly linear.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def OddRows.shift (w : OddRows) (a b s : ℝ) : OddRows :=
  ⟨w.x2,w.x3,w.x4+s,w.x5,w.x6+s*(w.x2-a),w.x7+s*(w.x3-b),
    w.x9+s*(w.x5-a*(w.x3-b)-b*(w.x2-a))⟩

def HalfRows.shift (h : HalfRows) (a b s : ℝ) : HalfRows :=
  ⟨h.x2,h.x3,h.x4+s/2,h.x5,h.x6+s/2*(h.x2-a),h.x7+s/2*(h.x3-b)⟩

theorem OddRows.divide_shift (w : OddRows) (a b s : ℝ) :
    (w.timesQ a b s).divide a b = w.shift a b s := by
  dsimp only [timesQ,divide,shift]
  congr 1 <;> ring

theorem HalfRows.root_shift (h : HalfRows) (a b s : ℝ) :
    (h.squared.shift a b s).root = h.shift a b s := by
  dsimp only [OddRows.root,squared,OddRows.shift,shift]
  congr 1 <;> ring

theorem HalfRows.restriction (h : HalfRows) (a b s : ℝ) :
    let w := (h.squared.timesQ a b s).divide a b
    w.residue + s*w.slope a b = 0 := by
  dsimp only
  rw [OddRows.divide_shift,OddRows.residue,OddRows.slope,h.root_shift]
  dsimp only [shift,squared,OddRows.shift]
  ring

def mixedMinor (F G : ℝ[X]) : ℝ :=
  let r := ratioAt F G
  let a := alphaQ r
  let b := betaQ r
  let w := (readOdd G).divide a b
  pairedMinor r (G.coeff 18-F.coeff 22/2) (G.coeff 17-F.coeff 21/2)
    w.residue (w.slope a b)

end
end StructureCompetition.PencilSelection

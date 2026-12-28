module

public import StructureCompetition.PencilSelection.CheckedSeries

/-!
# Evaluating the serial determinant in the actual monomial box

PAIR-OBSTRUCTION.md §3. The seven selected rows of the lower factor
are the drops 2, 3, 4, 5, 6, 7 and 9. Retain all products involving
these rows and the two recovered quartic parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure CheckedOdd where
  x2 : CheckedScalar
  x3 : CheckedScalar
  x4 : CheckedScalar
  x5 : CheckedScalar
  x6 : CheckedScalar
  x7 : CheckedScalar
  x9 : CheckedScalar

def CheckedOdd.val (w : CheckedOdd) : OddRows :=
  ⟨w.x2.val,w.x3.val,w.x4.val,w.x5.val,w.x6.val,w.x7.val,w.x9.val⟩

def checkedOdd (z : InBox) : CheckedOdd :=
  let g := checkedSecond z
  ⟨g 18,g 17,g 16,g 15,g 14,g 13,g 11⟩

def CheckedOdd.divide (g : CheckedOdd) (a b : CheckedScalar) : CheckedOdd :=
  let w2 := g.x2-a
  let w3 := g.x3-b
  let w4 := g.x4-a*w2
  let w5 := g.x5-a*w3-b*w2
  let w6 := g.x6-a*w4-b*w3
  let w7 := g.x7-a*w5-b*w4
  ⟨w2,w3,w4,w5,w6,w7,g.x9-a*w7-b*w6⟩

def CheckedOdd.residue (w : CheckedOdd) :=
  let h2 := w.x2/2
  let h3 := w.x3/2
  let h4 := (w.x4-h2.sq)/2
  let h5 := (w.x5-2*h2*h3)/2
  let h6 := (w.x6-h3.sq-2*h2*h4)/2
  let h7 := (w.x7-2*h2*h5-2*h3*h4)/2
  (w.x9-2*(h2*h7+h3*h6+h4*h5))/2

def CheckedOdd.slope (w : CheckedOdd) (a b : CheckedScalar) :=
  let h2 := w.x2/2
  let h3 := w.x3/2
  let h5 := (w.x5-2*h2*h3)/2
  (-(h5-a*h3-b*h2+2*a*b)/2)

def checkedMinor (z : InBox) :=
  let r := checkedLaurent z
  let a := checkedAlpha r
  let b := checkedBeta r
  let w := (checkedOdd z).divide a b
  checkedPaired r (checkedSecond z 18-checkedFirst z 22/2)
    (checkedSecond z 17-checkedFirst z 21/2) w.residue (w.slope a b)

theorem CheckedOdd.divide_val (g : CheckedOdd) (a b : CheckedScalar) :
    (g.divide a b).val = g.val.divide a.val b.val := rfl

theorem CheckedOdd.residue_val (g : CheckedOdd) : g.residue.val = g.val.residue := rfl

theorem CheckedOdd.slope_val (g : CheckedOdd) (a b : CheckedScalar) :
    (g.slope a b).val = g.val.slope a.val b.val := rfl

theorem checkedMinor_val (z : InBox) :
    (checkedMinor z).val = mixedMinor (seedF z.val) (seedG z.val) := by
  have he : ratioAt (seedF z.val) (seedG z.val) = fun n => (checkedLaurent z n).val :=
    funext (fun n => (checkedLaurent_val z n).symm)
  rw [mixedMinor,he]
  rfl

end
end StructureCompetition.PencilSelection

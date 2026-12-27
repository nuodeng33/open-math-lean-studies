module

public import StructureCompetition.PencilSelection.MixedElimination

/-!
# Square and quartic maps for the seven relevant rows

PAIR-OBSTRUCTION.md §3, equation (5). The missing first row makes
the eighth row irrelevant to the ninth. The retained coordinates
are indexed by the amount of drop from the leading coefficient.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure HalfRows where
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  x6 : ℝ
  x7 : ℝ

structure OddRows where
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  x6 : ℝ
  x7 : ℝ
  x9 : ℝ

def readHalf (H : ℝ[X]) : HalfRows :=
  ⟨H.coeff 6,H.coeff 5,H.coeff 4,H.coeff 3,H.coeff 2,H.coeff 1⟩

def readSquare (S : ℝ[X]) : OddRows :=
  ⟨S.coeff 14,S.coeff 13,S.coeff 12,S.coeff 11,S.coeff 10,S.coeff 9,S.coeff 7⟩

def readOdd (G : ℝ[X]) : OddRows :=
  ⟨G.coeff 18,G.coeff 17,G.coeff 16,G.coeff 15,G.coeff 14,G.coeff 13,G.coeff 11⟩

def HalfRows.squared (h : HalfRows) : OddRows :=
  ⟨2*h.x2, 2*h.x3, 2*h.x4+h.x2^2, 2*h.x5+2*h.x2*h.x3,
    2*h.x6+h.x3^2+2*h.x2*h.x4, 2*h.x7+2*h.x2*h.x5+2*h.x3*h.x4,
    2*(h.x2*h.x7+h.x3*h.x6+h.x4*h.x5)⟩

def OddRows.timesQ (w : OddRows) (a b s : ℝ) : OddRows :=
  ⟨w.x2+a,w.x3+b,w.x4+a*w.x2+s,w.x5+a*w.x3+b*w.x2,
    w.x6+a*w.x4+b*w.x3+s*w.x2,w.x7+a*w.x5+b*w.x4+s*w.x3,
    w.x9+a*w.x7+b*w.x6+s*w.x5⟩

def OddRows.divide (g : OddRows) (a b : ℝ) : OddRows :=
  let w2 := g.x2-a
  let w3 := g.x3-b
  let w4 := g.x4-a*w2
  let w5 := g.x5-a*w3-b*w2
  let w6 := g.x6-a*w4-b*w3
  let w7 := g.x7-a*w5-b*w4
  ⟨w2,w3,w4,w5,w6,w7,g.x9-a*w7-b*w6⟩

def OddRows.root (w : OddRows) : HalfRows :=
  let h2 := w.x2/2
  let h3 := w.x3/2
  let h4 := (w.x4-h2^2)/2
  let h5 := (w.x5-2*h2*h3)/2
  let h6 := (w.x6-h3^2-2*h2*h4)/2
  let h7 := (w.x7-2*h2*h5-2*h3*h4)/2
  ⟨h2,h3,h4,h5,h6,h7⟩

def OddRows.residue (w : OddRows) : ℝ :=
  (w.x9-w.root.squared.x9)/2

def OddRows.slope (w : OddRows) (a b : ℝ) : ℝ :=
  -(w.root.x5-a*w.root.x3-b*w.root.x2+2*a*b)/2

theorem OddRows.restore (w : OddRows) (a b : ℝ) :
    (w.timesQ a b 0).divide a b = w := by
  cases w
  dsimp only [timesQ,divide]
  congr 1 <;> ring

theorem HalfRows.restore (h : HalfRows) :
    h.squared.root = h := by
  cases h
  dsimp only [squared,OddRows.root]
  congr 1 <;> ring

end
end StructureCompetition.PencilSelection

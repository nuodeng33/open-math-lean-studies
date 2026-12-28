module

public import StructureCompetition.SignedGluing.Quotient

/-!
# The quotient square test and both input shifts

FIVE-JOINT.md §2. Polarization recovers the six product coordinates
from the cross vector and the desired square.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def subQuad (u v : Quad) : Quad := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩

def halfQuad (u : Quad) : Quad := ⟨u.a/2,u.b/2,u.c/2,u.d/2⟩

def squareTest (P : Prefix) (a : Quad) (m : Rows) :=
  (sqRows P a).combine m 1 (-4)

def fromSquare (P : Prefix) (a : Quad) (r : Rows) :=
  (sqRows P a).combine r (1/4) (-1/4)

theorem square_test (P : Prefix) (u v : Quad) :
    squareTest P (addQuad u v) (productRows P u v) = sqRows P (subQuad u v) := by
  simp only [squareTest,Rows.combine,sqRows,productRows,polar,addQuad,subQuad]
  congr 1 <;> ring

theorem from_square (P : Prefix) (a : Quad) (m : Rows) :
    fromSquare P a (squareTest P a m) = m := by
  cases m
  simp only [fromSquare,squareTest,Rows.combine]
  congr 1 <;> ring

theorem separated_inputs (P : Prefix) (a z : Quad) :
    ∃ u v, addQuad u v = a ∧ productRows P u v = fromSquare P a (sqRows P z) := by
  let u := halfQuad (addQuad a z)
  let v := halfQuad (subQuad a z)
  have ha : addQuad u v = a := by
    cases a
    simp only [u,v,halfQuad,addQuad,subQuad]
    congr 1 <;> ring
  have hz : subQuad u v = z := by
    cases z
    simp only [u,v,halfQuad,addQuad,subQuad]
    congr 1 <;> ring
  refine ⟨u,v,ha,?_⟩
  rw [← ha,← hz,← square_test,from_square]

end
end StructureCompetition.SignedGluing

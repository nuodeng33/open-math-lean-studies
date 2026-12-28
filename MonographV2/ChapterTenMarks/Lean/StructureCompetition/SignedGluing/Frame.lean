module

public import StructureCompetition.SignedGluing.OldCoordinates

/-!
# All sixteen coordinates under the monic square

FIVE-JOINT.md §2. The linear combination beneath the fixed T²
has independent coefficients at nonzero h. This statement retains
the old rows as well as the ten quotient rows.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev Coords := Four × Six × Six

def assembly (P : Prefix) (c : Coords) :=
  quotientValue P (readQuad c.1) (readRows c.2.1) + oldValue P c.2.2

def frame (P : Prefix) (c : Coords) :=
  P.T*P.operand (readQuad c.1) + P.rows (readRows c.2.1) + oldValue P c.2.2

def readSquare (P : Prefix) (c : Coords) :=
  squareTest P (readQuad c.1) (readRows c.2.1)

def assembleSquare (P : Prefix) (c : Coords) (r : Six) :=
  quotientValue P (readQuad c.1) (fromSquare P (readQuad c.1) (readRows r)) +
    oldValue P c.2.2

theorem assembly_eq (P : Prefix) (c : Coords) : assembly P c = P.T^2+frame P c := by
  rw [assembly,quotientValue,frame]
  ring

theorem square_assembly (P : Prefix) (c : Coords) :
    assembleSquare P c (rowsVector (readSquare P c)) = assembly P c := by
  rw [assembleSquare,rows_vector,readSquare,from_square,assembly]

theorem assembly_quotient (P : Prefix) (c : Coords) :
    QuotientAt P (assembly P c) (readQuad c.1) (readRows c.2.1) := by
  rw [QuotientAt,assembly,add_sub_cancel_left]
  exact old_value_mem _ _

theorem assemble_mark (P : Prefix) (c : Coords) (q : Quad) :
    MarkValue P (assembleSquare P c (rowsVector (sqRows P q))) := by
  apply product_of_square (a:=readQuad c.1) (z:=q)
  rw [QuotientAt,assembleSquare,rows_vector,add_sub_cancel_left]
  exact old_value_mem _ _

theorem WeakPoint.assemble {P : Prefix} {f g : ℝ[X]} (h : WeakPoint P f g) :
    ∃ c, f = assembly P c := by
  obtain ⟨a,m,hc⟩ := h.coords
  refine ⟨(quadVector a,rowsVector m,oldVector (f-quotientValue P a m)),?_⟩
  simp only [assembly,quad_vector,rows_vector,old_vector_eq hc,add_sub_cancel]

theorem frame_injective {P : Prefix} (hh : P.h ≠ 0) : Function.Injective (frame P) := by
  intro u v h
  have he : assembly P u = assembly P v := by rw [assembly_eq,assembly_eq,h]
  have hu := assembly_quotient P u
  rw [he] at hu
  obtain ⟨ha,hb⟩ := hu.unique (assembly_quotient P v) hh
  rw [assembly,assembly,ha,hb] at he
  have hc := congrArg oldVector (add_left_cancel he)
  rw [old_value_eq,old_value_eq] at hc
  exact Prod.ext ((read_quad _).symm.trans ((congrArg quadVector ha).trans (read_quad _)))
    (Prod.ext ((read_rows _).symm.trans ((congrArg rowsVector hb).trans (read_rows _))) hc)

end
end StructureCompetition.SignedGluing

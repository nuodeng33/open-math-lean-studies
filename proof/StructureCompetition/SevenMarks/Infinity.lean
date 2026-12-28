module

public import StructureCompetition.SevenMarks.Data

/-!
# The projective infinity condition is exactly a genuine product

SEVEN-MARK-BOUND-CHECK.md §1. The required tangent through q(W)
comes from the old four-dimensional shift in a twelve times eight
product. The argument is reversible without dividing by a row of W.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def difference (p u : Quad) : Quad :=
  ⟨p.a-2*u.a,p.b-2*u.b,p.c-2*u.c,p.d-2*u.d⟩

def halfDifference (p u : Quad) : Quad :=
  ⟨(p.a-u.a)/2,(p.b-u.b)/2,(p.c-u.c)/2,(p.d-u.d)/2⟩

theorem recover_difference (p u : Quad) :
    difference p (halfDifference p u) = u := by
  cases u
  simp only [difference,halfDifference]
  congr 1 <;> ring

theorem polar_direction (P : Prefix) (p u w : Quad) :
    rowsVector ((productRows P p w).combine (productRows P u w) 2 (-4)) =
      tangent (axes P) w (difference p u) := by
  funext i
  fin_cases i <;>
    simp [productRows,tangent,cross,rowsVector,Rows.combine,polar,difference,axes] <;> ring

theorem row_cancel (K A B : Rows) (h :
    rowsVector (K.combine A 2 (-4)) = rowsVector (K.combine B 2 (-4))) : A = B := by
  have he := congrArg readRows h
  rw [rows_vector,rows_vector] at he
  cases A
  cases B
  simp only [Rows.combine,Rows.mk.injEq] at he ⊢
  rcases he with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

variable (d : Data)

theorem Data.pure_position (h : d.P.h ≠ 0) : LowMark d.P d.G ↔ d.curve.infinite := by
  rw [d.low_iff h]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨difference (readQuad d.a.1) u,?_⟩
    simp only [curve,hu]
    exact polar_direction _ _ _ _
  rintro ⟨v,hv⟩
  let p := readQuad d.a.1
  let u := halfDifference p v
  have he := polar_direction d.P p u d.w
  rw [show difference p u = v from recover_difference _ _] at he
  exact ⟨u,row_cancel _ _ _ (Eq.trans hv he.symm)⟩

theorem Data.position_eq (h : d.P.h ≠ 0) : d.positions = d.curve.positions := by
  ext x
  cases x with
  | none => exact d.pure_position h
  | some t => exact d.finite_position h t

theorem Data.seven_positions (h : d.P.h ≠ 0) (hf : d.positions.Finite) :
    d.positions.ncard ≤ 7 := by
  rw [d.position_eq h] at hf ⊢
  exact Curve.finite_bound (d.valid h) hf

end
end StructureCompetition.SevenMarks

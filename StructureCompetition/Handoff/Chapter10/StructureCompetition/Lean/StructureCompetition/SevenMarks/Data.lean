module

public import StructureCompetition.SevenMarks.Finite

/-!
# The actual weak pencil and the 45 independent input entries

SEVEN-MARK-MAX.md §1. The upper and lower coordinates are the
complete cross vector, six square coordinates and six old terms.
The lower cross vector is normalized on H.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

abbrev Three := Fin 3 → ℝ

structure Data where
  P : Prefix
  a : Coords
  W : Three
  N : Six
  oldG : Six
  oldY : Six

def Data.w (d : Data) : Quad := ⟨1,d.W 0,d.W 1,d.W 2⟩

def Data.b (d : Data) : Coords := (quadVector d.w,d.N,d.oldG)

def Data.F (d : Data) := assembly d.P d.a
def Data.G (d : Data) := frame d.P d.b
def Data.Y (d : Data) := d.F*d.G+oldValue d.P d.oldY

def Data.curve (d : Data) : Curve :=
  ⟨axes d.P,rowsVector (readSquare d.P d.a),
    rowsVector ((productRows d.P (readQuad d.a.1) d.w).combine (readRows d.N) 2 (-4)),d.w⟩

def Data.positions (d : Data) : Set (Option ℝ) :=
  {t | match t with
    | none => LowMark d.P d.G
    | some x => mark d.P d.F d.G x}

variable (d : Data)

theorem Data.panel_eq : d.curve.panel = panel d.P d.a d.b := rfl

theorem Data.valid (hh : d.P.h ≠ 0) : d.curve.valid := ⟨hh,rfl⟩

theorem Data.finite_position (hh : d.P.h ≠ 0) (t : ℝ) :
    mark d.P d.F d.G t ↔ d.curve.marked t :=
  panel_mark hh d.a d.b t

theorem Data.operand : d.P.operand d.w ∈ d.P.V ∧
    (d.P.operand d.w).Monic ∧ (d.P.operand d.w).natDegree = 8 := by
  have e : d.P.operand d.w = d.P.H+(C (d.W 0)*d.P.L+
      C (d.W 1)*X^2+C (d.W 2)*X) := by
    simp only [Prefix.operand,w,map_one]
    ring
  refine ⟨U_le_V _ (operand_mem _ _),?_⟩
  rw [e]
  apply monic_extend (monic_H _) (degree_H _)
  unfold Prefix.L quartic
  compute_degree!

theorem Data.low_iff (hh : d.P.h ≠ 0) :
    LowMark d.P d.G ↔ ∃ u, readRows d.N = productRows d.P u d.w := by
  constructor
  · intro h
    exact pure_rows (b:=d.b) hh h
  rintro ⟨u,hu⟩
  obtain ⟨hp,hm⟩ := twelve_input d.P (operand_mem d.P u)
  refine ⟨_,hp,_,d.operand.1,hm,d.operand.2.2,?_⟩
  simp only [G,frame,b,quad_vector,hu]
  convert d.P.V.sub_mem (old_value_mem d.P d.oldG) (polar_mem d.P u d.w) using 1
  unfold productRows
  ring

end
end StructureCompetition.SevenMarks

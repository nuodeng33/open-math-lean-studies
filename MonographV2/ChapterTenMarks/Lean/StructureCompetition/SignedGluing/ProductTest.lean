module

public import StructureCompetition.SignedGluing.SquareTest

/-!
# The square criterion for a product and its converse

FIVE-JOINT.md §2. Each implication includes the complete old
readout. At h zero the construction from a square is still valid.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {P : Prefix} {f g : ℝ[X]} {a : Quad} {m : Rows}

theorem slot_input (h : f ∈ slots P) : ∃ u, P.operand u = f := by
  obtain ⟨a,b,c,d,rfl⟩ := slots_iff.mp h
  refine ⟨⟨a,b,c-b*P.d,d-b*P.e⟩,?_⟩
  simp only [Prefix.operand,Prefix.L,quartic,map_sub,map_mul]
  ring

theorem actual_coords (h : MarkValue P f) :
    ∃ u v, QuotientAt P f (addQuad u v) (productRows P u v) := by
  have hm : mark P f 0 0 := by simpa only [mark,MarkValue,mul_zero,add_zero] using h
  obtain ⟨a,ha,b,hb,hf⟩ := mark_offsets hm
  obtain ⟨u,rfl⟩ := slot_input ha
  obtain ⟨v,rfl⟩ := slot_input hb
  rw [mul_zero,add_zero] at hf
  refine ⟨u,v,?_⟩
  simpa only [QuotientAt,quotientValue,sub_add_sub_cancel] using P.V.add_mem hf (upper_reading P u v)

theorem product_of_square {z : Quad} (h : QuotientAt P f a (fromSquare P a (sqRows P z))) :
    MarkValue P f := by
  obtain ⟨u,v,ha,hm⟩ := separated_inputs P a z
  rw [← hm,← ha,QuotientAt,quotientValue] at h
  have hu := twelve_input P (operand_mem P u)
  have hv := twelve_input P (operand_mem P v)
  refine ⟨_,hu.1,_,hv.1,hu.2,hv.2,?_⟩
  simpa only [sub_sub_sub_cancel_right] using P.V.sub_mem h (upper_reading P u v)

theorem product_iff_square (h : QuotientAt P f a m) (hh : P.h ≠ 0) :
    MarkValue P f ↔ ∃ z, squareTest P a m = sqRows P z := by
  constructor
  · intro hf
    obtain ⟨u,v,he⟩ := actual_coords hf
    obtain ⟨rfl,rfl⟩ := h.unique he hh
    exact ⟨_,square_test P u v⟩
  rintro ⟨z,hz⟩
  apply product_of_square (P:=P) (a:=a) (z:=z)
  rwa [← hz,from_square]

end
end StructureCompetition.SignedGluing

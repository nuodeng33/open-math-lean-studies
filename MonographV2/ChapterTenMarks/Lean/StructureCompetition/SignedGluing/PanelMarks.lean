module

public import StructureCompetition.SignedGluing.PanelSmooth

/-!
# All finite positions and arbitrary product shifts

SIGNED-GLUING.md §3. A finite position is a genuine product if and
only if the panel gives a square there. This also holds at zero first
entry, without a discriminant condition.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem along_operand (P : Prefix) (u v : Quad) (t : ℝ) :
    P.operand (alongQuad u v t) = P.operand u + C t*P.operand v := by
  simp only [Prefix.operand,alongQuad,map_add,map_mul]
  ring

theorem along_value (P : Prefix) (a b : Coords) (t : ℝ) :
    QuotientAt P (assembly P a+C t*frame P b)
      (alongQuad (readQuad a.1) (readQuad b.1) t)
      ((readRows a.2.1).combine (readRows b.2.1) 1 t) := by
  rw [QuotientAt,assembly,frame,quotientValue,quotientValue,along_operand,
    read_combine,map_one,one_mul]
  convert P.V.add_mem (old_value_mem P a.2.2) (mul_C_mem t (old_value_mem P b.2.2)) using 1
  ring

theorem panel_mark {P : Prefix} (hh : P.h ≠ 0) (a b : Coords) (t : ℝ) :
    mark P (assembly P a) (frame P b) t ↔
      ∃ q : Quad, arcRows (panel P a b) t = rowsVector (sqRows P q) := by
  change MarkValue P (assembly P a+C t*frame P b) ↔ _
  rw [product_iff_square (along_value P a b t) hh,arc_rows]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,congrArg rowsVector hq⟩
  rintro ⟨q,hq⟩
  exact ⟨q,congrArg readRows hq⟩

theorem decoded.mark {L : Retract} {x : TrialSpace} (h : decoded L x) {t : ℝ}
    (ht : mark (pairBase x) (trialTop x) (secondTrial x) t) :
    ∃ q, arcRows (readPanel L x) t = rowsVector (sqRows (pairBase x) q) := by
  rw [h.2.1,h.2.2.1] at ht
  exact (panel_mark h.1 _ _ _).mp ht

end
end StructureCompetition.SignedGluing

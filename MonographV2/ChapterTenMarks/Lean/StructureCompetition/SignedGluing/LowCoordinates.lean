module

public import StructureCompetition.SignedGluing.PanelMarks

/-!
# Coordinates of a pure degree-twenty product

SIGNED-GLUING.md §3. A true pure twenty has a product decomposition
whose lower six coordinates are a polarization involving its cross vector.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {P : Prefix} {g : ℝ[X]} {b : Coords}

theorem pure_coords (h : LowMark P g) :
    ∃ u v, g-(P.T*P.operand v + P.rows (productRows P u v)) ∈ P.V := by
  obtain ⟨p,hp,q,hq,hm,hd,he⟩ := h
  have hq' := (high_augment (bounded_U P)
    (show 8 < P.T.natDegree by rw [degree_T];decide) hq).resolve_right
      (by rw [hd,degree_T];decide)
  obtain ⟨u,c,hc⟩ := operand_decompose P (monic_offset hp hm)
  obtain ⟨v,d,hv⟩ := operand_decompose P hq'
  have h₁ : p=P.T+(P.operand u+C c) := by rw [hc,add_sub_cancel]
  have h₂ := P.V.add_mem (T_mem P) (U_le_V P (operand_mem P u))
  have h₃ := P.V.add_mem (P.V.add_mem he (mul_C_mem c hq)) (mul_C_mem d h₂)
  refine ⟨u,v,?_⟩
  convert P.V.add_mem h₃ (polar_mem P u v) using 1
  rw [h₁,← hv,productRows]
  ring

theorem pure_rows (hh : P.h ≠ 0) (h : LowMark P (frame P b)) :
    ∃ u, readRows b.2.1 = productRows P u (readQuad b.1) := by
  obtain ⟨u,v,hv⟩ := pure_coords h
  have ha : QuotientAt P (assembly P b) v (productRows P u v) := by
    rw [assembly_eq,QuotientAt,quotientValue,add_assoc (P.T^2),add_sub_add_left_eq_sub]
    exact hv
  obtain ⟨h₁,h₂⟩ := (assembly_quotient P b).unique ha hh
  exact ⟨u,by rwa [h₁]⟩

end
end StructureCompetition.SignedGluing

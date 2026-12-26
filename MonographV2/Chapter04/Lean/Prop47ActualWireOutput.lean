import Prop47ActualClosedOutput
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace MultiplicationBudget.DropUnion
open Set Topology Polynomial
noncomputable section

/-- Actual six-product final polynomial output in coefficient coordinates:
one original gate weight vector and the eight free output coefficients. -/
def prop47WireOutput (s:Rank32.Shape):Set E32:=
  {p|∃ v:Fin 27→ℝ,∃ c:Fin 8→ℝ,∑ i,c i • wireBasis8 s v i=p}

def prop47ActualShapeSpaces (s:Rank32.Shape):Set Mat33:=
  match s with
  | .square16=>ActualSpacesA
  | .product20=>ActualSpacesB
  | .product24=>ActualSpacesC

lemma prop47_shape_spaces_character (s:Rank32.Shape) (P:Mat33):
    P∈prop47ActualShapeSpaces s ↔ P∈Gr8 ∧ ∃ v:Fin 27→ℝ,∀ i:Fin 8,
      matVec33 P (wireBasis8 s v i)=wireBasis8 s v i := by
  cases s with
  | square16 => exact mem_ActualSpaces_iff_wireBasis8 .square16 P
  | product20 => exact mem_ActualSpaces_iff_wireBasis8 .product20 P
  | product24 => exact mem_ActualSpaces_iff_wireBasis8 .product24 P

/-- The projection representation uses exactly the original literal final
wire outputs, including their arbitrary linear output coefficients. -/
theorem prop47_actual_shape_output_eq_wire (s:Rank32.Shape):
    prop47Output (prop47ActualShapeSpaces s)=prop47WireOutput s:=by
  ext p
  constructor
  · rintro ⟨P,hP,hfixP⟩
    obtain ⟨hGr,v,hfix⟩:=(prop47_shape_spaces_character s P).mp hP
    have hspan:subspaceOfProj P=Submodule.span ℝ (range (wireBasis8 s v)):=
      (eq_projOfFrame_gramSchmidt8_of_fixes hGr (linearIndependent_wireBasis8 s v) hfix).1
    have hp:p∈subspaceOfProj P:=(mem_subspaceOfProj_iff _ _).mpr hfixP
    rw [hspan] at hp
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    exact ⟨v,c,hc⟩
  · rintro ⟨v,c,hc⟩
    let G:=gramSchmidt8 (wireBasis8 s v)
    obtain ⟨hFr,hspan⟩:=span_gramSchmidt8 (linearIndependent_wireBasis8 s v)
    let P:=projOfFrame G
    have hGr:P∈Gr8:=⟨G,hFr,rfl⟩
    have hSub:subspaceOfProj P=Submodule.span ℝ (range (wireBasis8 s v)):=
      (subspaceOfProj_projOfFrame hFr).trans hspan
    have hfix (i:Fin 8):matVec33 P (wireBasis8 s v i)=wireBasis8 s v i:=by
      apply (mem_subspaceOfProj_iff _ _).mp
      rw [hSub]
      exact Submodule.subset_span ⟨i,rfl⟩
    have hP':P∈prop47ActualShapeSpaces s:=
      (prop47_shape_spaces_character s P).mpr ⟨hGr,v,hfix⟩
    refine ⟨P,hP',?_⟩
    apply (mem_subspaceOfProj_iff _ _).mp
    rw [hSub]
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,hc⟩

theorem prop47_actual_dominant_wire_outputs:
    prop47Output (ActualSpacesA ∪ ActualSpacesB ∪ ActualSpacesC)=
      prop47WireOutput .square16 ∪ prop47WireOutput .product20 ∪ prop47WireOutput .product24:=by
  have hu (A B:Set Mat33):prop47Output (A∪B)=prop47Output A∪prop47Output B:=by
    ext p
    constructor
    · rintro ⟨P,(hA|hB),hp⟩
      · exact Or.inl ⟨P,hA,hp⟩
      · exact Or.inr ⟨P,hB,hp⟩
    · rintro (⟨P,hP,hp⟩|⟨P,hP,hp⟩)
      · exact ⟨P,Or.inl hP,hp⟩
      · exact ⟨P,Or.inr hP,hp⟩
  rw [hu,hu]
  rw [←prop47_actual_shape_output_eq_wire .square16,
    ←prop47_actual_shape_output_eq_wire .product20,
    ←prop47_actual_shape_output_eq_wire .product24]
  rfl

#print axioms prop47_actual_shape_output_eq_wire
#print axioms prop47_actual_dominant_wire_outputs
end
end MultiplicationBudget.DropUnion

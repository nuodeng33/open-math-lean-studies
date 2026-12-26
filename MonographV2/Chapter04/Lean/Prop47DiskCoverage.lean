import Prop47OriginalUnframedNoFill
import Ch4.LiteralSphere
import Ch4.Dense
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
set_option maxRecDepth 1400

/-- The actual original unframed filling in Omega implies coverage of all
degree-32 targets, because any missing target produces the forbidden
continuous disk in Gr8(Pi31). -/
theorem prop47_original_unframed_coverage (F:Prop47Disk25→Mat33)
    (hc:Continuous F) (hΩ:∀ x,F x∈OmegaUnion)
    (hB:∀ P:DropSphere24,F (prop47DiskBoundary P)=sphereProj P.val):
      ∀ p:E32,p (Fin.last 32)≠0→∃ G∈OmegaHatUnion,p∈Submodule.span ℝ (Set.range G) := by
  intro p hp
  by_contra hm
  push Not at hm
  obtain ⟨T,hTc,hTf,hTp⟩:=prop47_actual_disk_frame_lift F hc
    (fun x=>OmegaUnion_subset_Gr8 (hΩ x))
  have hframe:∀ Q∈range T,IsFrame8 Q:=by rintro _ ⟨x,rfl⟩;exact hTf x
  have hmiss:∀ Q∈range T,p∉Submodule.span ℝ (range Q):=by
    rintro _ ⟨x,rfl⟩
    exact hm (T x) ⟨hTf x,by rw [hTp x];exact hΩ x⟩
  obtain ⟨hΨ,hpi,_⟩:=stiefel_retraction_of_missed_target hframe hp hmiss
  let Ψ:(Fin 8→E32)→Fin 8→E32:=fun G=>gramSchmidt8 (fun i=>projAlong p (G i))
  let G:C(Prop47Disk25,Prop47FramePi31):=
    ⟨fun x=>⟨Ψ (T x),hpi _ ⟨x,rfl⟩⟩,
      (continuousOn_univ.mp (hΨ.comp hTc.continuousOn (fun x _=>⟨x,rfl⟩))).subtype_mk _⟩
  apply prop47_no_frame_disk G
  intro P
  let z:=prop47DiskBoundary P
  have ht:projOfFrame (T z)=sphereProj P.val:=(hTp z).trans (hB P)
  have hpiT:IsFrame8Pi31 (T z):=prop47_frame_in_Pi31 (hTf z)
    (by rw [ht];exact sphereProj_mem_Gr8Pi31 P.property)
  have hfix:(fun i=>projAlong p (T z i))=T z:=by
    funext i
    exact projAlong_eq_self_of_inPi31 p (hpiT.2 i)
  change projOfFrame (gramSchmidt8 (fun i=>projAlong p (T z i)))=sphereProj P.val
  rw [hfix,←ht]
  symm
  apply (eq_projOfFrame_gramSchmidt8_of_fixes ⟨T z,hTf z,rfl⟩
    (isFrame8_linearIndependent (hTf z)) ?_).2
  intro i
  apply (mem_subspaceOfProj_iff _ _).mp
  rw [subspaceOfProj_projOfFrame (hTf z)]
  exact Submodule.subset_span ⟨i,rfl⟩

/-- Proposition 4.7, original unframed double-cover disk version. -/
theorem prop47_original_unframed_closed_dominant
    (F:Prop47Disk25→Mat33) (hc:Continuous F) (hΩ:∀ d,F d∈OmegaUnion)
    (hB:∀ P:DropSphere24,F (prop47DiskBoundary P)=sphereProj P.val):
    closure (prop47Output (ActualSpacesA ∪ ActualSpacesB ∪ ActualSpacesC))=univ:=
  prop47_all_target_closed_output (prop47_original_unframed_coverage F hc hΩ hB)

theorem prop47_original_unframed_closed_wire_dominant
    (F:Prop47Disk25→Mat33) (hc:Continuous F) (hΩ:∀ d,F d∈OmegaUnion)
    (hB:∀ P:DropSphere24,F (prop47DiskBoundary P)=sphereProj P.val):
    closure (prop47WireOutput .square16 ∪ prop47WireOutput .product20 ∪
      prop47WireOutput .product24)=univ:=by
  rw [←prop47_actual_dominant_wire_outputs]
  exact prop47_original_unframed_closed_dominant F hc hΩ hB

theorem unframed_full_coverage (h : UnframedBounds) : FullCoverage := by
  obtain ⟨F,hc,hΩ,hB⟩ := h
  rw [fullCoverage_iff_actual]
  exact prop47_original_unframed_closed_dominant F hc hΩ hB

#print axioms prop47_original_unframed_closed_dominant
#print axioms prop47_original_unframed_closed_wire_dominant
#print axioms unframed_full_coverage
#print axioms prop47_original_unframed_coverage
end
end MultiplicationBudget.DropUnion

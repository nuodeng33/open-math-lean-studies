import DropUnion.GrassmannianCore
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.ClusterPt
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section

/-- Union of the actual plane ranges, not a larger family of arbitrary
eight-planes inside an already closed cone. -/
def prop47Output (S:Set Mat33):Set E32:={p|∃ P∈S,matVec33 P p=p}

lemma prop47MatVec_continuous:Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2):=by
  refine continuous_pi fun i=>?_ 
  unfold matVec33
  apply continuous_finsetSum
  intro j _
  have hA:Continuous (fun z:Mat33×E32=>z.1 i j):=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  exact hA.mul ((continuous_apply j).comp continuous_snd)

/-- Compactness of actual limiting projectors makes their union of ranges
closed even though each range is unbounded. -/
theorem prop47_output_closed {S:Set Mat33} (hS:IsCompact S):IsClosed (prop47Output S):=by
  let : CompactSpace S:=isCompact_iff_compactSpace.mp hS
  let I:Set (S×E32):={z|matVec33 z.1.val z.2=z.2}
  have hA:Continuous (fun z:S×E32=>z.1.val):=
    (continuous_subtypeVal : Continuous (Subtype.val : S→Mat33)).comp continuous_fst
  have hB:Continuous (fun z:S×E32=>z.2):=continuous_snd
  have hC:Continuous (fun z:S×E32=>matVec33 z.1.val z.2):=by
    refine continuous_pi fun i=>?_
    unfold matVec33
    apply continuous_finsetSum
    intro j _
    have hR:Continuous (fun z:S×E32=>z.1.val i):=(continuous_apply i).comp hA
    exact ((continuous_apply j).comp hR).mul ((continuous_apply j).comp hB)
  have hI:IsClosed I:=isClosed_eq hC hB
  have he:Prod.snd '' I = prop47Output S:=by
    ext p
    constructor
    · rintro ⟨⟨P,q⟩,hq,rfl⟩
      exact ⟨P.val,P.property,hq⟩
    · rintro ⟨P,hP,hp⟩
      exact ⟨(⟨P,hP⟩,p),hp,rfl⟩
  rw [←he]
  exact isClosedMap_snd_of_compactSpace _ hI

/-- The original closure of actual dominant outputs equals the union of
the three genuine compactified families. Both containments are proved. -/
theorem prop47_actual_closed_dominant_output:
    closure (prop47Output (ActualSpacesA ∪ ActualSpacesB ∪ ActualSpacesC))=
      prop47Output OmegaUnion := by
  let S:=ActualSpacesA ∪ ActualSpacesB ∪ ActualSpacesC
  have hS:closure S=OmegaUnion:=by simp [S,OmegaUnion,OmegaA,OmegaB,OmegaC,closure_union]
  have hGr:S⊆Gr8:=by
    rintro P ((hA|hB)|hC)
    · exact ActualSpacesA_subset_Gr8 hA
    · exact ActualSpacesB_subset_Gr8 hB
    · exact ActualSpacesC_subset_Gr8 hC
  change closure (prop47Output S)=prop47Output OmegaUnion
  apply subset_antisymm
  · apply closure_minimal _ (prop47_output_closed isCompact_OmegaUnion)
    rintro p ⟨P,hP,hp⟩
    exact ⟨P,by rw [←hS];exact subset_closure hP,hp⟩
  · rintro p ⟨P,hP,hp⟩
    have hc:Continuous (fun Q:Mat33=>matVec33 Q p):=by
      refine continuous_pi fun i=>?_
      unfold matVec33
      apply continuous_finsetSum
      intro j _
      have hR:Continuous (fun Q:Mat33=>Q i):=continuous_apply i
      exact ((continuous_apply j).comp hR).mul continuous_const
    have hP':P∈closure S:=by rw [hS];exact hP
    have he:=mem_closure_image hc.continuousAt hP'
    rw [hp] at he
    apply closure_mono _ he
    rintro q ⟨Q,hQ,rfl⟩
    refine ⟨Q,hQ,?_⟩
    rw [←matVec33_matMul33,(mem_Gr8_symm_idem (hGr hQ)).2]

/-- All degree-32 coverage forces the full closed output, by actual
continuity at the lower-degree boundary. -/
theorem prop47_all_target_closed_output
    (h:∀ p:E32,p (Fin.last 32)≠0→∃ F∈OmegaHatUnion,p∈Submodule.span ℝ (range F)):
    closure (prop47Output (ActualSpacesA ∪ ActualSpacesB ∪ ActualSpacesC))=univ:=by
  rw [prop47_actual_closed_dominant_output]
  apply eq_univ_of_forall
  intro p
  have hp32 (q:E32) (hq:q (Fin.last 32)≠0):q∈prop47Output OmegaUnion:=by
    obtain ⟨F,hF,hqF⟩:=h q hq
    refine ⟨projOfFrame F,hF.2,?_⟩
    apply (mem_subspaceOfProj_iff _ _).mp
    rw [subspaceOfProj_projOfFrame hF.1]
    exact hqF
  by_cases hp:p (Fin.last 32)≠0
  · exact hp32 p hp
  · let g:ℝ→E32:=fun a=>p+a • e32
    have hg:Continuous g:=continuous_const.add (continuous_id.smul continuous_const)
    have h0:(0:ℝ)∈closure ({0}ᶜ:Set ℝ):=by rw [closure_compl_singleton];exact mem_univ _
    have hm:=mem_closure_image hg.continuousAt h0
    have hg0:g 0=p:=by simp [g]
    rw [hg0] at hm
    have hs:g '' ({0}ᶜ:Set ℝ)⊆prop47Output OmegaUnion:=by
      rintro q ⟨a,ha,rfl⟩
      apply hp32
      have ha':a≠0:=ha
      change p (Fin.last 32)+a*e32 (Fin.last 32)≠0
      rw [not_ne_iff.mp hp]
      simpa [e32,ebasis] using ha'
    have hcl:=closure_mono hs hm
    simpa only [(prop47_output_closed isCompact_OmegaUnion).closure_eq] using hcl

#print axioms prop47_actual_closed_dominant_output
#print axioms prop47_all_target_closed_output
end
end MultiplicationBudget.DropUnion

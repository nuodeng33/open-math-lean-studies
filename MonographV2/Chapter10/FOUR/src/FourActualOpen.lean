import FourBoundaryFinal
import FourActualComponents
import TransportClosed
open Filter Set Topology MF01.General MF01.Transport
open scoped Topology
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

def encodeLead (x : OutChart) : LeadVec := ⟨outputEncode x,by rw [(outputEncode_top x).1]; exact x.1.property⟩
theorem encodeLead_cont : Continuous encodeLead := outputEncode_cont.subtype_mk _
theorem encodeLead_left : Function.LeftInverse outputDecodeFull encodeLead := outputDecodeFull_encode
theorem encodeLead_closedEmbedding : IsClosedEmbedding encodeLead where
  toIsEmbedding := encodeLead_left.isEmbedding outputDecodeFull_cont encodeLead_cont
  isClosed_range := by
    have h : range encodeLead = {v | encodeLead (outputDecodeFull v)=v} := by
      ext v
      constructor
      · rintro ⟨x,rfl⟩; simp [encodeLead_left x]
      · intro hv; exact ⟨_,hv⟩
    rw [h]
    exact isClosed_eq (encodeLead_cont.comp outputDecodeFull_cont) continuous_id

theorem lead_openEmbedding : IsOpenEmbedding (Subtype.val : LeadVec→Fin 17→ℝ) := by
  exact (isOpen_ne.preimage (continuous_apply (16 : Fin 17))).isOpenEmbedding_subtypeVal

def rawLead (z : RawDomain) : LeadVec :=
  ⟨rawMap 4 z.val,z.property⟩
theorem rawLead_eq (z : RawDomain) :
    rawLead z = encodeLead (productOut (fullProductHomeo z)) :=
  Subtype.ext (raw_to_product_output z)

def outReorder : (BaseFree×Four) ≃ₜ OutChart where
  toFun x := (x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)
  invFun x := ((x.1,x.2.1,x.2.2.1,x.2.2.2.1),x.2.2.2.2)
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def sourceReorder : ProductChart ≃ₜ ((BaseFree×Five)×Passive) where
  toFun x := ((x.1,x.2.2),x.2.1)
  invFun x := (x.1.1,x.2,x.1.2)
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def freeChart (x : BaseFree×Five) : BaseFree×Four := (x.1,chart x.2)

theorem product_open_iff (x : ProductChart) : RelOpenAt productOut x ↔ chartOpen x.2.2 := by
  let f : (BaseFree×Five)×Passive → BaseFree×Four := fun x => freeChart x.1
  have h1 : productOut = outReorder ∘ (f ∘ sourceReorder) := rfl
  rw [h1]
  rw [targetEmbedding outReorder outReorder.isOpenEmbedding (f ∘ sourceReorder) x]
  rw [sourceHomeo sourceReorder f x]
  change RelOpenAt (fun a : (BaseFree×Five)×Passive => freeChart a.1) ((x.1,x.2.2),x.2.1) ↔ _
  rw [passiveProjection freeChart x.2.1 (x.1,x.2.2)]
  exact passiveProduct chart x.1 x.2.2

theorem raw_full_open_iff (z : RawDomain) :
    RelOpenAt (rawMap 4) z.val ↔ chartGood (fullProductHomeo z).2.2 := by
  rw [← sourceOpenDense (fullDegree_open 4) (fullDegree_dense 4) (rawMap 4) (continuous_rawMap 4) z]
  change RelOpenAt ((Subtype.val : LeadVec→Fin 17→ℝ) ∘ rawLead) z ↔ _
  rw [targetEmbedding (Subtype.val : LeadVec→Fin 17→ℝ) lead_openEmbedding rawLead z]
  have hh : rawLead = encodeLead ∘ (productOut ∘ fullProductHomeo) := funext rawLead_eq
  rw [hh,targetClosedEmbedding encodeLead encodeLead_closedEmbedding (productOut ∘ fullProductHomeo) z,
    sourceHomeo fullProductHomeo productOut z,product_open_iff,chart_open_iff]

/-- Actual raw degree boundary exclusion applies to all weights, not just the
normalized chart. -/
theorem raw_lower_not_open (z : RawWeights 4) (hz : z ∉ fullDegree 4) :
    ¬ RelOpenAt (rawMap 4) z := by
  have hL : closure (range (rawMap 4))=closure attainable := by
    congr 1
    ext v
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨rawPoly 4 p,rawPoly_feasible 4 p,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨q,hq⟩ := rawPoly_complete hp
      exact ⟨q,by rw [show rawMap 4 q = coeffVec (rawPoly 4 q) from rfl,hq]⟩
  intro ho
  have h := ho univ univ_mem
  rw [image_univ,hL] at h
  obtain ⟨V,hV,hzV,hsub⟩ := mem_nhdsWithin.mp h
  have hn : (rawPoly 4 z).coeff 16=0 := not_ne_iff.mp hz
  apply no_lower_raw_lift_open (rawPoly_feasible 4 z) hn
  refine ⟨V,hV,hzV,?_⟩
  intro v hv
  have hv' := hsub ⟨hv.1,hv.2⟩
  obtain ⟨x,rfl⟩ := hv'
  exact ⟨rawPoly 4 x,rawPoly_feasible 4 x,rfl⟩

#print axioms raw_full_open_iff
#print axioms raw_lower_not_open
end
end MF01.FourBoundary

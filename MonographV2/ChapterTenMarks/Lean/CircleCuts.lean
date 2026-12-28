import LineCuts
import PuncturedCircle
import Mathlib.Topology.Homeomorph.Lemmas
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
noncomputable section
open Classical
theorem card_components_congr {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] (e:X ≃ₜ Y):
    Nat.card (ConnectedComponents X)=Nat.card (ConnectedComponents Y) :=by
  apply Nat.card_congr
  apply (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph ?_).toEquiv
  intro y
  have he:e ⁻¹' {y}={e.symm y}:=by ext x;exact e.toEquiv.eq_symm_apply.symm
  rw [he];exact isConnected_singleton
theorem count_via_puncture {X:Type*} [TopologicalSpace X] [DecidableEq X]
    (s:Finset X) (p:X) (hp:p∈s) (e:{x:X // x≠p} ≃ₜ ℝ) :
    Nat.card (ConnectedComponents {x:X // x∉s})=s.card :=by
  let a (x:↥(s.erase p)):{x:X // x≠p}:=⟨x.val,(Finset.mem_erase.mp x.property).1⟩
  let t:Finset ℝ:=(s.erase p).attach.image (fun x=>e (a x))
  have hin:Function.Injective (fun x=>e (a x)):=by
    intro x y h;exact Subtype.ext (congrArg (fun z:{z:X // z≠p}=>z.val) (e.injective h))
  have tc:t.card+1=s.card:=by
    change ((s.erase p).attach.image (fun x=>e (a x))).card+1=s.card
    rw [Finset.card_image_of_injective _ hin,Finset.card_attach,Finset.card_erase_of_mem hp]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p,hp⟩)
  have mem (x:{x:X // x≠p}):e x∈t ↔ x.val∈s:=by
    constructor
    · intro h
      obtain ⟨j,_,hj⟩:=Finset.mem_image.mp h
      have eqj:j.val=x.val:=congrArg Subtype.val (e.injective hj)
      exact eqj ▸ (Finset.mem_erase.mp j.property).2
    · intro h
      let j:↥(s.erase p):=⟨x.val,Finset.mem_erase.mpr ⟨x.property,h⟩⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,rfl⟩
  let k:{x:X // x∉s} ≃ₜ {x:{x:X // x≠p} // x.val∉s}:=
    ⟨⟨fun x=>⟨⟨x.val,fun eq=>x.property (eq ▸ hp)⟩,x.property⟩,fun y=>⟨y.val.val,y.property⟩,
      fun _=>rfl,fun _=>rfl⟩,(continuous_subtypeVal.subtype_mk _).subtype_mk _,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let e':{x:{x:X // x≠p} // x.val∉s} ≃ₜ {y:ℝ // y∉t}:=e.subtype (fun x=>(mem x).not.symm)
  rw [card_components_congr (k.trans e'),line_components,tc]
theorem real_circle_cut_count {X:Type*} [TopologicalSpace X] [DecidableEq X] (r:ℝ) (hr:0<r)
    (e:circleSet r ≃ₜ X) (s:Finset X) (hn:s.Nonempty):
    Nat.card (ConnectedComponents {x:X // x∉s})=s.card:=by
  obtain ⟨p,hp⟩:=hn
  obtain ⟨f⟩:=punctured_circle_equiv r hr (e.symm p)
  let k:{x:X // x≠p} ≃ₜ {z:circleSet r // z≠e.symm p}:=e.symm.subtype (fun x=>e.symm.injective.ne_iff.symm)
  exact count_via_puncture s p hp (k.trans f)
#print axioms real_circle_cut_count
end
end Chapter10.WeakJacobian.Paper.Pert

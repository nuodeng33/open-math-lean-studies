import Prop47ActualFrame32Homeo
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- The exact original last-vector fiber over the first seven standard vectors. -/
abbrev Prop47RawFrameFiber := {F:Prop47FramePi31 // ∀ i:Fin 7,
  F.val i.castSucc=ebasis ⟨i.val,by omega⟩}

lemma prop47SphereFrame_first (P:E32) (i:Fin 7):
    sphereFrame P i.castSucc=ebasis ⟨i.val,by omega⟩ := by
  unfold sphereFrame
  simp

lemma prop47SphereFrame_last (P:E32):sphereFrame P (Fin.last 7)=P := by
  unfold sphereFrame
  simp

lemma prop47SphereFrame_continuous : Continuous sphereFrame := by
  refine continuous_pi fun i=>?_
  unfold sphereFrame
  by_cases h:i.val<7
  · simp only [h];exact continuous_const
  · simp only [h];exact continuous_id

lemma prop47RawFiber_last_mem (F:Prop47RawFrameFiber):
    F.val.val (Fin.last 7)∈DropSphere24 := by
  refine ⟨?_,F.val.property.2 _,?_⟩
  · intro k hk
    let i:Fin 7:=⟨k.val,by omega⟩
    have h:=F.val.property.1 i.castSucc (Fin.last 7)
    rw [F.property i,dot33_ebasis_left,ite_eq_right (Fin.castSucc_ne_last i)] at h
    change F.val.val (Fin.last 7) ⟨i.val,by omega⟩=0 at h
    have he:(⟨i.val,by omega⟩:Fin 33)=k:=Fin.ext rfl
    simpa only [he] using h
  · have h:=F.val.property.1 (Fin.last 7) (Fin.last 7)
    simpa [normSq33] using h

/-- Homeomorphism identifying the literal sphere in the original manuscript
with the actual last-vector fiber; no appeal to an abstract tube or frame. -/
def prop47SphereFiberHomeo : DropSphere24 ≃ₜ Prop47RawFrameFiber where
  toFun P:=⟨⟨sphereFrame P.val,sphereFrame_isFrame8Pi31 P.property⟩,
    fun i=>prop47SphereFrame_first P.val i⟩
  invFun F:=⟨F.val.val (Fin.last 7),prop47RawFiber_last_mem F⟩
  left_inv P:=Subtype.ext (prop47SphereFrame_last P.val)
  right_inv F:=by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact prop47SphereFrame_last _
    · exact (prop47SphereFrame_first _ j).trans (F.property j).symm
  continuous_toFun:=((prop47SphereFrame_continuous.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun:=((continuous_apply (Fin.last 7)).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

#print axioms prop47SphereFiberHomeo
end
end MultiplicationBudget.DropUnion

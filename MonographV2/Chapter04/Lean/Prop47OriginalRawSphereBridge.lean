import Prop47NativeStiefelSphere
import Prop47ActualSphereFiber
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
open TauCeti.finiteOrthonormalFrame
noncomputable section
set_option maxRecDepth 1400

/-- Exact correspondence of the original first-seven fixed raw frame fiber
with the native Stiefel forgetLast fiber. Only the degree-32 zero coordinate
is removed; the actual ordered standard first seven vectors are retained. -/
lemma prop47_raw_native_fiber_predicate (F:Prop47FramePi31):
    (∀ i:Fin 7,F.val i.castSucc=ebasis ⟨i.val,by omega⟩) ↔
      prop47p7 (prop47Frame32Homeo F)∈({prop47Standard7}:Set (Prop47NativeFrame 7)) := by
  rw [mem_singleton_iff]
  constructor
  · intro h
    ext i k
    change prop47Drop32 (F.val i.castSucc) k=prop47Standard7.val i k
    rw [h i]
    simp [prop47Drop32,prop47Standard7,standard,Pi.single_apply,ebasis,Fin.ext_iff]
  · intro h i
    ext k
    refine Fin.lastCases ?_ (fun j=>?_) k
    · have htop:=F.property.2 i.castSucc
      change F.val i.castSucc (Fin.last 32)=ebasis ⟨i.val,by omega⟩ (Fin.last 32)
      change F.val i.castSucc (Fin.last 32)=0 at htop
      have hne:(32:Fin 33)≠⟨i.val,by omega⟩:=by
        intro he
        have hh:=congrArg (fun k:Fin 33=>k.val) he
        change 32=i.val at hh
        omega
      simpa [ebasis,hne] using htop
    · have hh:=congrArg (fun G:Prop47NativeFrame 7=>G.val i j) h
      change F.val i.castSucc j.castSucc=prop47Standard7.val i j at hh
      simpa [prop47Standard7,standard,Pi.single_apply,ebasis,Fin.ext_iff] using hh

def prop47RawNativeFiberHomeo : Prop47RawFrameFiber ≃ₜ Prop47NativeFiber7 :=
  prop47Frame32Homeo.subtype prop47_raw_native_fiber_predicate

def prop47OriginalSphereNativeFiber : DropSphere24 ≃ₜ Prop47NativeFiber7 :=
  prop47SphereFiberHomeo.trans prop47RawNativeFiberHomeo

def prop47OriginalSphereFrame : C(DropSphere24,Prop47FramePi31) :=
  ⟨fun P=>⟨sphereFrame P.val,sphereFrame_isFrame8Pi31 P.property⟩,
    (prop47SphereFrame_continuous.comp continuous_subtypeVal).subtype_mk _⟩

lemma prop47_original_native_fiber_map :
    prop47Frame32Homeo.toContinuousMap.comp prop47OriginalSphereFrame =
      (prop47p7.fiberι prop47Standard7).hom.comp prop47OriginalSphereNativeFiber.toContinuousMap:=by
  ext P i k
  rfl

#print axioms prop47_raw_native_fiber_predicate
#print axioms prop47OriginalSphereNativeFiber
#print axioms prop47OriginalSphereFrame
#print axioms prop47_original_native_fiber_map
end
end MultiplicationBudget.DropUnion

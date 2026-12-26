import Prop47OriginalUnframedPi
import DropUnion.Prop47SphereProjectorCore
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
set_option maxRecDepth 1400

/-- A continuous lift over the actual 25-ball with canonical degree-drop
projector boundary is impossible in the actual eight-frame space in Pi31.
The boundary lift is NOT assumed to equal the canonical ordered frame. -/
theorem prop47_no_frame_disk (F:C(Prop47Disk25,Prop47FramePi31))
    (hF:∀ P:DropSphere24,projOfFrame (F (prop47DiskBoundary P)).val=sphereProj P.val):False:=by
  let S:=fun P:DropSphere24=>(prop47OriginalSphereFrame P).val
  let T:=fun P:DropSphere24=>(F (prop47DiskBoundary P)).val
  have hS:∀ P,IsFrame8 (S P):=fun P=>(prop47OriginalSphereFrame P).property.1
  have hT:∀ P,IsFrame8 (T P):=fun P=>(F (prop47DiskBoundary P)).property.1
  have hP:∀ P,projOfFrame (T P)=projOfFrame (S P):=hF
  let g:C(DropSphere24,Prop47Orthogonal8):=⟨prop47GaugeAt S T hS hT hP,
    prop47GaugeAt_continuous _ _ (continuous_subtypeVal.comp prop47OriginalSphereFrame.continuous)
      (continuous_subtypeVal.comp (F.continuous.comp prop47DiskBoundary.continuous)) _ _ _⟩
  let K:=prop47Frame32Homeo.toContinuousMap.comp F
  have he:prop47NativeAction.comp (g.prodMk prop47SphereNative)=K.comp prop47DiskBoundary:=by
    apply ContinuousMap.ext
    intro P
    exact prop47NativeGauge_exact (prop47OriginalSphereFrame P) (F (prop47DiskBoundary P)) (hP P)
  apply prop47GaugeTwist_not_null g
  rw [he]
  exact ⟨_,⟨prop47DiskBoundaryHomotopy K⟩⟩

/-- Original unframed no-fill in Gr8(Pi31), using the actual disk lift
and actual continuous orthogonal gauge above. -/
theorem prop47_no_grassmann_disk (F:Prop47Disk25→Mat33) (hc:Continuous F)
    (hgr:∀ x,F x∈Gr8Pi31)
    (hB:∀ P:DropSphere24,F (prop47DiskBoundary P)=sphereProj P.val):False:=by
  obtain ⟨G,hG⟩:=prop47_actual_disk_frame_Pi31 F hc hgr
  apply prop47_no_frame_disk G
  intro P
  rw [hG,hB]

#print axioms prop47_no_frame_disk
#print axioms prop47_no_grassmann_disk
end
end MultiplicationBudget.DropUnion

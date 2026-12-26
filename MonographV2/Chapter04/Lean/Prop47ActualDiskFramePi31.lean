import Prop47ActualDiskFrameLift
import Prop47ActualFrame32Homeo
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- Every orthonormal frame of an actual degree-drop projector is itself
in the degree-drop hyperplane; no choice of boundary gauge is assumed. -/
theorem prop47_frame_in_Pi31 {F:Fin 8→E32} (hF:IsFrame8 F)
    (hP:projOfFrame F∈Gr8Pi31):IsFrame8Pi31 F := by
  obtain ⟨G,hG,he⟩:=hP
  have hsum:(∑ i:Fin 8,F i (Fin.last 32)*F i (Fin.last 32))=0:=by
    have h:=congrFun (congrFun he (Fin.last 32)) (Fin.last 32)
    change (∑ i:Fin 8,G i (Fin.last 32)*G i (Fin.last 32))=
      (∑ i:Fin 8,F i (Fin.last 32)*F i (Fin.last 32)) at h
    have hz:∀ i,G i (Fin.last 32)=0:=hG.2
    simp only [hz,mul_zero,Finset.sum_const_zero] at h
    exact h.symm
  refine ⟨hF,fun i=>?_⟩
  have hi:F i (Fin.last 32)*F i (Fin.last 32)≤
      ∑ j:Fin 8,F j (Fin.last 32)*F j (Fin.last 32):=
    Finset.single_le_sum (fun j _=>mul_self_nonneg (F j (Fin.last 32))) (Finset.mem_univ i)
  rw [hsum] at hi
  change F i (Fin.last 32)=0
  nlinarith [mul_self_nonneg (F i (Fin.last 32))]

/-- A genuine family in the degree-drop Grassmannian over the disk has a
continuous lift into its actual orthonormal frame space. -/
theorem prop47_actual_disk_frame_Pi31 (P:Prop47Disk25→Mat33)
    (hP:Continuous P) (hgr:∀ x,P x∈Gr8Pi31):
    ∃ F:C(Prop47Disk25,Prop47FramePi31),∀ x,projOfFrame (F x).val=P x := by
  have hGr:∀ x,P x∈Gr8:=by
    intro x
    obtain ⟨G,hG,hEq⟩:=hgr x
    exact ⟨G,hG.1,hEq⟩
  obtain ⟨F,hFc,hFr,hProj⟩:=prop47_actual_disk_frame_lift P hP hGr
  have hpi:∀ x,IsFrame8Pi31 (F x):=fun x=>prop47_frame_in_Pi31 (hFr x)
    (by rw [hProj x];exact hgr x)
  exact ⟨⟨fun x=>⟨F x,hpi x⟩,hFc.subtype_mk hpi⟩,hProj⟩

#print axioms prop47_frame_in_Pi31
#print axioms prop47_actual_disk_frame_Pi31
end
end MultiplicationBudget.DropUnion

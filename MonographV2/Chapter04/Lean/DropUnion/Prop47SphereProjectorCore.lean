module
public import DropUnion.FramePublicAPI
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric
noncomputable section

/-- Grassmannian projector `P ↦ projOfFrame (sphereFrame P)` of the degree-drop `24`-sphere
(`DROP-FLAG` §1). -/
def sphereProj (P : E32) : Mat33 :=
  projOfFrame (sphereFrame P)

/-- Every point of `DropSphere24` maps into `Gr8Pi31` under `sphereProj`. -/
theorem sphereProj_mem_Gr8Pi31 {P : E32} (hP : P ∈ DropSphere24) :
    sphereProj P ∈ Gr8Pi31 :=
  ⟨sphereFrame P, sphereFrame_isFrame8Pi31 hP, rfl⟩

/-- `sphereProj` is continuous on `E32` (and hence on `DropSphere24`). -/
theorem continuous_sphereProj : Continuous sphereProj := by
  have hcont_frame : Continuous sphereFrame := by
    refine continuous_pi fun i => continuous_pi fun a => ?_
    unfold sphereFrame
    by_cases hi : i.val < 7
    · simp only [hi, ↓reduceDIte]; exact continuous_const
    · simp only [hi, ↓reduceDIte]; exact continuous_apply a
  exact cont_projOfFrame.comp hcont_frame

#print axioms sphereProj
#print axioms sphereProj_mem_Gr8Pi31
#print axioms continuous_sphereProj
end
end MultiplicationBudget.DropUnion

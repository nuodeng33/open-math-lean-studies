import Ch4Geom.L003

-- Source ActualPivotDualReadJointContinuous
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
set_option maxHeartbeats 60000

theorem dualLocalRead_joint_continuousOn (s:Rank32.Shape):
    ContinuousOn (fun q:Mat33×E32=>dualLocalRead s q.1 q.2)
      {q:Mat33×E32|(pivotBlock8 (normPivotIndex s) q.1).det≠0} := by
  let g:(Nonpivot25 s→ℝ)→FlatLocal25:=fun v=>v ∘ (dualLocalIndex s).symm
  have hg:Continuous g:=by
    apply continuous_pi
    intro i
    exact continuous_apply ((dualLocalIndex s).symm i)
  let f:Mat33×E32→(Nonpivot25 s→ℝ):=fun q=>actualPerpDualRead25 s q.1 q.2
  have hf:ContinuousOn f {q:Mat33×E32|(pivotBlock8 (normPivotIndex s) q.1).det≠0}:=
    actualPerpDualRead_vector_continuousOn s
  change ContinuousOn (g ∘ f) _
  exact hg.comp_continuousOn hf

#print axioms dualLocalRead_joint_continuousOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

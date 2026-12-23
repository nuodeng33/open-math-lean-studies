module

public import StructureCompetition.Physical45.PackedReadout

/-! Single-position coefficients in layer 3. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

lemma arm_36 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 36 = w 6*d 8 + w 7*d 7 + 2*d 0*d 3*d 5 + 1/2*d 3*d 6 + 1/2*d 4*d 5 + 1/2*d 4*d 6*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_37 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 37 = -2*w 0*w 3*d 7 + w 0*w 4*d 7 + 2*w 0*d 0*d 5 + 1/2*w 0*d 6 + w 1*w 3*d 7 + w 2*d 5 + w 2*d 6*v + 2*w 3*d 0*d 3 + 1/2*w 3*d 4 + w 5*d 3 + w 5*d 4*v + 2*w 6*d 0*d 1 + 1/2*w 6*d 2 + w 6*d 7 + w 7*d 1 + w 7*d 2*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_38 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 38 = 2*w 0*w 3*d 0 - 2*w 0*w 3*d 1 - 2*w 0*w 3*d 2*v + w 0*w 4*d 1 + w 0*w 4*d 2*v + w 0*w 5 + w 1*w 3*d 1 + w 1*w 3*d 2*v + w 1*d 5 + w 1*d 6*v + w 2*w 3 + 2*w 2*w 5*v + w 4*d 3 + w 4*d 4*v + 2*w 6*d 0 + w 6*d 1 + w 6*d 2*v + w 7 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_39 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 39 = -2*w 0*w 3 + 2*w 0*w 4 + 2*w 1*w 3 + 2*w 1*w 5*v + 2*w 2*w 4*v + 2*w 6 + 2*w 7*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_40 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 40 = -4*w 0*w 3*v + 2*w 0*w 4*v + 2*w 1*w 3*v + 2*w 1*w 4*v + 2*w 6*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_41 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 41 = 0 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]

end
end StructureCompetition.Physical45.Radial

module

public import StructureCompetition.Physical45.PackedReadout

/-! Single-position coefficients in layer 1. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

lemma arm_12 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 12 = d 11 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]

lemma arm_13 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 13 = w 0*d 8 + w 2*d 7 + 2*d 0*d 1*d 3 + 1/2*d 1*d 4 + 1/2*d 2*d 3 + 1/2*d 2*d 4*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_14 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 14 = 2*w 0*d 0*d 1 + 1/2*w 0*d 2 + w 1*d 7 + w 2*d 1 + w 2*d 2*v + 2*d 0*d 3 + 1/2*d 4 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_15 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 15 = 2*w 0*d 0 + w 1*d 1 + w 1*d 2*v + w 2 + d 3 + d 4*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_16 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 16 = w 0 + w 1 + 2*w 2*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_17 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 17 = 2*w 1*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

end
end StructureCompetition.Physical45.Radial

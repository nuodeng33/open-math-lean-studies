module

public import StructureCompetition.Physical45.PackedReadout

/-! Single-position coefficients in layer 0. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

lemma arm_0 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 0 = d 10 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]

lemma arm_1 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 1 = d 9 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]

lemma arm_2 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 2 = d 0*d 1^2 + 1/2*d 1*d 2 + 1/4*d 2^2*v + d 8 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_3 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 3 = 2*d 0*d 1 + 1/2*d 2 + d 7 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_4 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 4 = d 0 + d 1 + d 2*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_5 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 5 = 1 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]

lemma arm_6 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 6 = v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]

end
end StructureCompetition.Physical45.Radial

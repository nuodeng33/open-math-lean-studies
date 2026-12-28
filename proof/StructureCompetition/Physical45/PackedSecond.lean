module

public import StructureCompetition.Physical45.PackedReadout

/-! Single-position coefficients in layer 2. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

lemma arm_24 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 24 = d 0*d 3^2 + 1/2*d 3*d 4 + 1/4*d 4^2*v + d 12 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_25 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 25 = 2*w 0*d 0*d 3 + 1/2*w 0*d 4 + w 2*d 3 + w 2*d 4*v + w 3*d 8 + w 5*d 7 + 2*d 0*d 1*d 5 + 1/2*d 1*d 6 + 1/2*d 2*d 5 + 1/2*d 2*d 6*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_26 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 26 = w 0^2*d 0 + w 0*w 2 + w 1*d 3 + w 1*d 4*v + w 2^2*v + 2*w 3*d 0*d 1 + 1/2*w 3*d 2 + w 4*d 7 + w 5*d 1 + w 5*d 2*v + 2*d 0*d 5 + 1/2*d 6 := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_27 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 27 = w 0*w 1 + 2*w 1*w 2*v + 2*w 3*d 0 + w 4*d 1 + w 4*d 2*v + w 5 + d 5 + d 6*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_28 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 28 = w 1^2*v + w 3 + w 4 + 2*w 5*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

lemma arm_29 (w : Eleven) (d : Thirteen) (v : ℝ) :
    arm w d v 29 = 2*w 4*v := by
  norm_num [arm,side,mulN,mulM,rowN,rowM,rowH,rowT]
  ring

end
end StructureCompetition.Physical45.Radial

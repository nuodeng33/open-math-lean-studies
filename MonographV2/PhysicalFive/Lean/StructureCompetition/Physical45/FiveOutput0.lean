module
public import StructureCompetition.Physical45.FiveFactors
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
set_option maxHeartbeats 3000000 in
theorem fiveOutput8 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 2 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput12 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 3 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput16 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 4 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput20 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 5 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput24 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 6 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput28 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 7 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput32 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 8 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput36 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 9 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
set_option maxHeartbeats 3000000 in
theorem fiveOutput40 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 10 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
end
end StructureCompetition.Physical45.Radial

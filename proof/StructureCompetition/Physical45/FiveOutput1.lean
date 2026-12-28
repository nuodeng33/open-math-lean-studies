module
public import StructureCompetition.Physical45.FiveFactors
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
set_option maxHeartbeats 3000000 in
theorem fiveOutput5 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 13 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput9 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 14 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput13 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 15 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput17 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 16 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput21 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 17 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput25 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 18 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput29 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 19 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput33 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 20 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput37 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 21 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf
set_option maxHeartbeats 3000000 in
theorem fiveOutput41 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 22 = 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]
end
end StructureCompetition.Physical45.Radial

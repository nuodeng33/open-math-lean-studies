module
public import StructureCompetition.Physical45.FiveFactors
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
set_option maxHeartbeats 3000000 in
theorem fiveOutput3 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 36 = fiveTarget 0 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput7 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 37 = fiveTarget 1 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput11 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 38 = fiveTarget 2 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput15 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 39 = fiveTarget 3 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput19 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 40 = fiveTarget 4 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput23 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 41 = fiveTarget 5 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput27 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 42 = fiveTarget 6 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput31 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 43 = fiveTarget 7 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput35 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 44 = fiveTarget 8 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
set_option maxHeartbeats 3000000 in
theorem fiveOutput39 {k : ℝ} (_hk : k^3 = alpha5) :
 target (shared5 k) (sextic k) (quintic k) 45 = fiveTarget 9 := by
 norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,rowH,rowT,shared5,sextic,quintic,fiveTarget]; ring_nf; norm_num [_hk,alpha5]
end
end StructureCompetition.Physical45.Radial

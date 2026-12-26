module

public import TensorFrontiers.TR10.Cubic.Instance.Atlas

/-! Kernel check of the step tables. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

open Normalize.Sparse

private theorem dual_step_0_143 : block (stepOk dualG dualC) 0 143 = true := by decide +kernel
private theorem dual_step_143_144 : block (stepOk dualG dualC) 143 144 = true := by decide +kernel
private theorem dual_step_0_287 : block (stepOk dualG dualC) 0 287 = true :=
  block_join (lo := 0) (a := 143) (b := 144) dual_step_0_143 dual_step_143_144
private theorem dual_step_287_144 : block (stepOk dualG dualC) 287 144 = true := by decide +kernel
private theorem dual_step_431_144 : block (stepOk dualG dualC) 431 144 = true := by decide +kernel
private theorem dual_step_287_288 : block (stepOk dualG dualC) 287 288 = true :=
  block_join (lo := 287) (a := 144) (b := 144) dual_step_287_144 dual_step_431_144
private theorem dual_step_0_575 : block (stepOk dualG dualC) 0 575 = true :=
  block_join (lo := 0) (a := 287) (b := 288) dual_step_0_287 dual_step_287_288
private theorem dual_step_575_144 : block (stepOk dualG dualC) 575 144 = true := by decide +kernel
private theorem dual_step_719_144 : block (stepOk dualG dualC) 719 144 = true := by decide +kernel
private theorem dual_step_575_288 : block (stepOk dualG dualC) 575 288 = true :=
  block_join (lo := 575) (a := 144) (b := 144) dual_step_575_144 dual_step_719_144
private theorem dual_step_863_144 : block (stepOk dualG dualC) 863 144 = true := by decide +kernel
private theorem dual_step_1007_144 : block (stepOk dualG dualC) 1007 144 = true := by decide +kernel
private theorem dual_step_863_288 : block (stepOk dualG dualC) 863 288 = true :=
  block_join (lo := 863) (a := 144) (b := 144) dual_step_863_144 dual_step_1007_144
private theorem dual_step_575_576 : block (stepOk dualG dualC) 575 576 = true :=
  block_join (lo := 575) (a := 288) (b := 288) dual_step_575_288 dual_step_863_288
private theorem dual_step_0_1151 : block (stepOk dualG dualC) 0 1151 = true :=
  block_join (lo := 0) (a := 575) (b := 576) dual_step_0_575 dual_step_575_576
private theorem dual_step_1151_144 : block (stepOk dualG dualC) 1151 144 = true := by decide +kernel
private theorem dual_step_1295_144 : block (stepOk dualG dualC) 1295 144 = true := by decide +kernel
private theorem dual_step_1151_288 : block (stepOk dualG dualC) 1151 288 = true :=
  block_join (lo := 1151) (a := 144) (b := 144) dual_step_1151_144 dual_step_1295_144
private theorem dual_step_1439_144 : block (stepOk dualG dualC) 1439 144 = true := by decide +kernel
private theorem dual_step_1583_144 : block (stepOk dualG dualC) 1583 144 = true := by decide +kernel
private theorem dual_step_1439_288 : block (stepOk dualG dualC) 1439 288 = true :=
  block_join (lo := 1439) (a := 144) (b := 144) dual_step_1439_144 dual_step_1583_144
private theorem dual_step_1151_576 : block (stepOk dualG dualC) 1151 576 = true :=
  block_join (lo := 1151) (a := 288) (b := 288) dual_step_1151_288 dual_step_1439_288
private theorem dual_step_1727_144 : block (stepOk dualG dualC) 1727 144 = true := by decide +kernel
private theorem dual_step_1871_144 : block (stepOk dualG dualC) 1871 144 = true := by decide +kernel
private theorem dual_step_1727_288 : block (stepOk dualG dualC) 1727 288 = true :=
  block_join (lo := 1727) (a := 144) (b := 144) dual_step_1727_144 dual_step_1871_144
private theorem dual_step_2015_144 : block (stepOk dualG dualC) 2015 144 = true := by decide +kernel
private theorem dual_step_2159_144 : block (stepOk dualG dualC) 2159 144 = true := by decide +kernel
private theorem dual_step_2015_288 : block (stepOk dualG dualC) 2015 288 = true :=
  block_join (lo := 2015) (a := 144) (b := 144) dual_step_2015_144 dual_step_2159_144
private theorem dual_step_1727_576 : block (stepOk dualG dualC) 1727 576 = true :=
  block_join (lo := 1727) (a := 288) (b := 288) dual_step_1727_288 dual_step_2015_288
private theorem dual_step_1151_1152 : block (stepOk dualG dualC) 1151 1152 = true :=
  block_join (lo := 1151) (a := 576) (b := 576) dual_step_1151_576 dual_step_1727_576
private theorem dual_step_0_2303 : block (stepOk dualG dualC) 0 2303 = true :=
  block_join (lo := 0) (a := 1151) (b := 1152) dual_step_0_1151 dual_step_1151_1152
private theorem dual_step_2303_144 : block (stepOk dualG dualC) 2303 144 = true := by decide +kernel
private theorem dual_step_2447_144 : block (stepOk dualG dualC) 2447 144 = true := by decide +kernel
private theorem dual_step_2303_288 : block (stepOk dualG dualC) 2303 288 = true :=
  block_join (lo := 2303) (a := 144) (b := 144) dual_step_2303_144 dual_step_2447_144
private theorem dual_step_2591_144 : block (stepOk dualG dualC) 2591 144 = true := by decide +kernel
private theorem dual_step_2735_144 : block (stepOk dualG dualC) 2735 144 = true := by decide +kernel
private theorem dual_step_2591_288 : block (stepOk dualG dualC) 2591 288 = true :=
  block_join (lo := 2591) (a := 144) (b := 144) dual_step_2591_144 dual_step_2735_144
private theorem dual_step_2303_576 : block (stepOk dualG dualC) 2303 576 = true :=
  block_join (lo := 2303) (a := 288) (b := 288) dual_step_2303_288 dual_step_2591_288
private theorem dual_step_2879_144 : block (stepOk dualG dualC) 2879 144 = true := by decide +kernel
private theorem dual_step_3023_144 : block (stepOk dualG dualC) 3023 144 = true := by decide +kernel
private theorem dual_step_2879_288 : block (stepOk dualG dualC) 2879 288 = true :=
  block_join (lo := 2879) (a := 144) (b := 144) dual_step_2879_144 dual_step_3023_144
private theorem dual_step_3167_144 : block (stepOk dualG dualC) 3167 144 = true := by decide +kernel
private theorem dual_step_3311_144 : block (stepOk dualG dualC) 3311 144 = true := by decide +kernel
private theorem dual_step_3167_288 : block (stepOk dualG dualC) 3167 288 = true :=
  block_join (lo := 3167) (a := 144) (b := 144) dual_step_3167_144 dual_step_3311_144
private theorem dual_step_2879_576 : block (stepOk dualG dualC) 2879 576 = true :=
  block_join (lo := 2879) (a := 288) (b := 288) dual_step_2879_288 dual_step_3167_288
private theorem dual_step_2303_1152 : block (stepOk dualG dualC) 2303 1152 = true :=
  block_join (lo := 2303) (a := 576) (b := 576) dual_step_2303_576 dual_step_2879_576
private theorem dual_step_3455_144 : block (stepOk dualG dualC) 3455 144 = true := by decide +kernel
private theorem dual_step_3599_144 : block (stepOk dualG dualC) 3599 144 = true := by decide +kernel
private theorem dual_step_3455_288 : block (stepOk dualG dualC) 3455 288 = true :=
  block_join (lo := 3455) (a := 144) (b := 144) dual_step_3455_144 dual_step_3599_144
private theorem dual_step_3743_144 : block (stepOk dualG dualC) 3743 144 = true := by decide +kernel
private theorem dual_step_3887_144 : block (stepOk dualG dualC) 3887 144 = true := by decide +kernel
private theorem dual_step_3743_288 : block (stepOk dualG dualC) 3743 288 = true :=
  block_join (lo := 3743) (a := 144) (b := 144) dual_step_3743_144 dual_step_3887_144
private theorem dual_step_3455_576 : block (stepOk dualG dualC) 3455 576 = true :=
  block_join (lo := 3455) (a := 288) (b := 288) dual_step_3455_288 dual_step_3743_288
private theorem dual_step_4031_144 : block (stepOk dualG dualC) 4031 144 = true := by decide +kernel
private theorem dual_step_4175_144 : block (stepOk dualG dualC) 4175 144 = true := by decide +kernel
private theorem dual_step_4031_288 : block (stepOk dualG dualC) 4031 288 = true :=
  block_join (lo := 4031) (a := 144) (b := 144) dual_step_4031_144 dual_step_4175_144
private theorem dual_step_4319_144 : block (stepOk dualG dualC) 4319 144 = true := by decide +kernel
private theorem dual_step_4463_144 : block (stepOk dualG dualC) 4463 144 = true := by decide +kernel
private theorem dual_step_4319_288 : block (stepOk dualG dualC) 4319 288 = true :=
  block_join (lo := 4319) (a := 144) (b := 144) dual_step_4319_144 dual_step_4463_144
private theorem dual_step_4031_576 : block (stepOk dualG dualC) 4031 576 = true :=
  block_join (lo := 4031) (a := 288) (b := 288) dual_step_4031_288 dual_step_4319_288
private theorem dual_step_3455_1152 : block (stepOk dualG dualC) 3455 1152 = true :=
  block_join (lo := 3455) (a := 576) (b := 576) dual_step_3455_576 dual_step_4031_576
private theorem dual_step_2303_2304 : block (stepOk dualG dualC) 2303 2304 = true :=
  block_join (lo := 2303) (a := 1152) (b := 1152) dual_step_2303_1152 dual_step_3455_1152
private theorem dual_step_0_4607 : block (stepOk dualG dualC) 0 4607 = true :=
  block_join (lo := 0) (a := 2303) (b := 2304) dual_step_0_2303 dual_step_2303_2304
private theorem dual_step_4607_144 : block (stepOk dualG dualC) 4607 144 = true := by decide +kernel
private theorem dual_step_4751_144 : block (stepOk dualG dualC) 4751 144 = true := by decide +kernel
private theorem dual_step_4607_288 : block (stepOk dualG dualC) 4607 288 = true :=
  block_join (lo := 4607) (a := 144) (b := 144) dual_step_4607_144 dual_step_4751_144
private theorem dual_step_4895_144 : block (stepOk dualG dualC) 4895 144 = true := by decide +kernel
private theorem dual_step_5039_144 : block (stepOk dualG dualC) 5039 144 = true := by decide +kernel
private theorem dual_step_4895_288 : block (stepOk dualG dualC) 4895 288 = true :=
  block_join (lo := 4895) (a := 144) (b := 144) dual_step_4895_144 dual_step_5039_144
private theorem dual_step_4607_576 : block (stepOk dualG dualC) 4607 576 = true :=
  block_join (lo := 4607) (a := 288) (b := 288) dual_step_4607_288 dual_step_4895_288
private theorem dual_step_5183_144 : block (stepOk dualG dualC) 5183 144 = true := by decide +kernel
private theorem dual_step_5327_144 : block (stepOk dualG dualC) 5327 144 = true := by decide +kernel
private theorem dual_step_5183_288 : block (stepOk dualG dualC) 5183 288 = true :=
  block_join (lo := 5183) (a := 144) (b := 144) dual_step_5183_144 dual_step_5327_144
private theorem dual_step_5471_144 : block (stepOk dualG dualC) 5471 144 = true := by decide +kernel
private theorem dual_step_5615_144 : block (stepOk dualG dualC) 5615 144 = true := by decide +kernel
private theorem dual_step_5471_288 : block (stepOk dualG dualC) 5471 288 = true :=
  block_join (lo := 5471) (a := 144) (b := 144) dual_step_5471_144 dual_step_5615_144
private theorem dual_step_5183_576 : block (stepOk dualG dualC) 5183 576 = true :=
  block_join (lo := 5183) (a := 288) (b := 288) dual_step_5183_288 dual_step_5471_288
private theorem dual_step_4607_1152 : block (stepOk dualG dualC) 4607 1152 = true :=
  block_join (lo := 4607) (a := 576) (b := 576) dual_step_4607_576 dual_step_5183_576
private theorem dual_step_5759_144 : block (stepOk dualG dualC) 5759 144 = true := by decide +kernel
private theorem dual_step_5903_144 : block (stepOk dualG dualC) 5903 144 = true := by decide +kernel
private theorem dual_step_5759_288 : block (stepOk dualG dualC) 5759 288 = true :=
  block_join (lo := 5759) (a := 144) (b := 144) dual_step_5759_144 dual_step_5903_144
private theorem dual_step_6047_144 : block (stepOk dualG dualC) 6047 144 = true := by decide +kernel
private theorem dual_step_6191_144 : block (stepOk dualG dualC) 6191 144 = true := by decide +kernel
private theorem dual_step_6047_288 : block (stepOk dualG dualC) 6047 288 = true :=
  block_join (lo := 6047) (a := 144) (b := 144) dual_step_6047_144 dual_step_6191_144
private theorem dual_step_5759_576 : block (stepOk dualG dualC) 5759 576 = true :=
  block_join (lo := 5759) (a := 288) (b := 288) dual_step_5759_288 dual_step_6047_288
private theorem dual_step_6335_144 : block (stepOk dualG dualC) 6335 144 = true := by decide +kernel
private theorem dual_step_6479_144 : block (stepOk dualG dualC) 6479 144 = true := by decide +kernel
private theorem dual_step_6335_288 : block (stepOk dualG dualC) 6335 288 = true :=
  block_join (lo := 6335) (a := 144) (b := 144) dual_step_6335_144 dual_step_6479_144
private theorem dual_step_6623_144 : block (stepOk dualG dualC) 6623 144 = true := by decide +kernel
private theorem dual_step_6767_144 : block (stepOk dualG dualC) 6767 144 = true := by decide +kernel
private theorem dual_step_6623_288 : block (stepOk dualG dualC) 6623 288 = true :=
  block_join (lo := 6623) (a := 144) (b := 144) dual_step_6623_144 dual_step_6767_144
private theorem dual_step_6335_576 : block (stepOk dualG dualC) 6335 576 = true :=
  block_join (lo := 6335) (a := 288) (b := 288) dual_step_6335_288 dual_step_6623_288
private theorem dual_step_5759_1152 : block (stepOk dualG dualC) 5759 1152 = true :=
  block_join (lo := 5759) (a := 576) (b := 576) dual_step_5759_576 dual_step_6335_576
private theorem dual_step_4607_2304 : block (stepOk dualG dualC) 4607 2304 = true :=
  block_join (lo := 4607) (a := 1152) (b := 1152) dual_step_4607_1152 dual_step_5759_1152
private theorem dual_step_6911_144 : block (stepOk dualG dualC) 6911 144 = true := by decide +kernel
private theorem dual_step_7055_144 : block (stepOk dualG dualC) 7055 144 = true := by decide +kernel
private theorem dual_step_6911_288 : block (stepOk dualG dualC) 6911 288 = true :=
  block_join (lo := 6911) (a := 144) (b := 144) dual_step_6911_144 dual_step_7055_144
private theorem dual_step_7199_144 : block (stepOk dualG dualC) 7199 144 = true := by decide +kernel
private theorem dual_step_7343_144 : block (stepOk dualG dualC) 7343 144 = true := by decide +kernel
private theorem dual_step_7199_288 : block (stepOk dualG dualC) 7199 288 = true :=
  block_join (lo := 7199) (a := 144) (b := 144) dual_step_7199_144 dual_step_7343_144
private theorem dual_step_6911_576 : block (stepOk dualG dualC) 6911 576 = true :=
  block_join (lo := 6911) (a := 288) (b := 288) dual_step_6911_288 dual_step_7199_288
private theorem dual_step_7487_144 : block (stepOk dualG dualC) 7487 144 = true := by decide +kernel
private theorem dual_step_7631_144 : block (stepOk dualG dualC) 7631 144 = true := by decide +kernel
private theorem dual_step_7487_288 : block (stepOk dualG dualC) 7487 288 = true :=
  block_join (lo := 7487) (a := 144) (b := 144) dual_step_7487_144 dual_step_7631_144
private theorem dual_step_7775_144 : block (stepOk dualG dualC) 7775 144 = true := by decide +kernel
private theorem dual_step_7919_144 : block (stepOk dualG dualC) 7919 144 = true := by decide +kernel
private theorem dual_step_7775_288 : block (stepOk dualG dualC) 7775 288 = true :=
  block_join (lo := 7775) (a := 144) (b := 144) dual_step_7775_144 dual_step_7919_144
private theorem dual_step_7487_576 : block (stepOk dualG dualC) 7487 576 = true :=
  block_join (lo := 7487) (a := 288) (b := 288) dual_step_7487_288 dual_step_7775_288
private theorem dual_step_6911_1152 : block (stepOk dualG dualC) 6911 1152 = true :=
  block_join (lo := 6911) (a := 576) (b := 576) dual_step_6911_576 dual_step_7487_576
private theorem dual_step_8063_144 : block (stepOk dualG dualC) 8063 144 = true := by decide +kernel
private theorem dual_step_8207_144 : block (stepOk dualG dualC) 8207 144 = true := by decide +kernel
private theorem dual_step_8063_288 : block (stepOk dualG dualC) 8063 288 = true :=
  block_join (lo := 8063) (a := 144) (b := 144) dual_step_8063_144 dual_step_8207_144
private theorem dual_step_8351_144 : block (stepOk dualG dualC) 8351 144 = true := by decide +kernel
private theorem dual_step_8495_144 : block (stepOk dualG dualC) 8495 144 = true := by decide +kernel
private theorem dual_step_8351_288 : block (stepOk dualG dualC) 8351 288 = true :=
  block_join (lo := 8351) (a := 144) (b := 144) dual_step_8351_144 dual_step_8495_144
private theorem dual_step_8063_576 : block (stepOk dualG dualC) 8063 576 = true :=
  block_join (lo := 8063) (a := 288) (b := 288) dual_step_8063_288 dual_step_8351_288
private theorem dual_step_8639_144 : block (stepOk dualG dualC) 8639 144 = true := by decide +kernel
private theorem dual_step_8783_144 : block (stepOk dualG dualC) 8783 144 = true := by decide +kernel
private theorem dual_step_8639_288 : block (stepOk dualG dualC) 8639 288 = true :=
  block_join (lo := 8639) (a := 144) (b := 144) dual_step_8639_144 dual_step_8783_144
private theorem dual_step_8927_144 : block (stepOk dualG dualC) 8927 144 = true := by decide +kernel
private theorem dual_step_9071_144 : block (stepOk dualG dualC) 9071 144 = true := by decide +kernel
private theorem dual_step_8927_288 : block (stepOk dualG dualC) 8927 288 = true :=
  block_join (lo := 8927) (a := 144) (b := 144) dual_step_8927_144 dual_step_9071_144
private theorem dual_step_8639_576 : block (stepOk dualG dualC) 8639 576 = true :=
  block_join (lo := 8639) (a := 288) (b := 288) dual_step_8639_288 dual_step_8927_288
private theorem dual_step_8063_1152 : block (stepOk dualG dualC) 8063 1152 = true :=
  block_join (lo := 8063) (a := 576) (b := 576) dual_step_8063_576 dual_step_8639_576
private theorem dual_step_6911_2304 : block (stepOk dualG dualC) 6911 2304 = true :=
  block_join (lo := 6911) (a := 1152) (b := 1152) dual_step_6911_1152 dual_step_8063_1152
private theorem dual_step_4607_4608 : block (stepOk dualG dualC) 4607 4608 = true :=
  block_join (lo := 4607) (a := 2304) (b := 2304) dual_step_4607_2304 dual_step_6911_2304
private theorem dual_step_0_9215 : block (stepOk dualG dualC) 0 9215 = true :=
  block_join (lo := 0) (a := 4607) (b := 4608) dual_step_0_4607 dual_step_4607_4608
private theorem dual_step_9215_143 : block (stepOk dualG dualC) 9215 143 = true := by decide +kernel
private theorem dual_step_9358_144 : block (stepOk dualG dualC) 9358 144 = true := by decide +kernel
private theorem dual_step_9215_287 : block (stepOk dualG dualC) 9215 287 = true :=
  block_join (lo := 9215) (a := 143) (b := 144) dual_step_9215_143 dual_step_9358_144
private theorem dual_step_9502_144 : block (stepOk dualG dualC) 9502 144 = true := by decide +kernel
private theorem dual_step_9646_144 : block (stepOk dualG dualC) 9646 144 = true := by decide +kernel
private theorem dual_step_9502_288 : block (stepOk dualG dualC) 9502 288 = true :=
  block_join (lo := 9502) (a := 144) (b := 144) dual_step_9502_144 dual_step_9646_144
private theorem dual_step_9215_575 : block (stepOk dualG dualC) 9215 575 = true :=
  block_join (lo := 9215) (a := 287) (b := 288) dual_step_9215_287 dual_step_9502_288
private theorem dual_step_9790_144 : block (stepOk dualG dualC) 9790 144 = true := by decide +kernel
private theorem dual_step_9934_144 : block (stepOk dualG dualC) 9934 144 = true := by decide +kernel
private theorem dual_step_9790_288 : block (stepOk dualG dualC) 9790 288 = true :=
  block_join (lo := 9790) (a := 144) (b := 144) dual_step_9790_144 dual_step_9934_144
private theorem dual_step_10078_144 : block (stepOk dualG dualC) 10078 144 = true := by decide +kernel
private theorem dual_step_10222_144 : block (stepOk dualG dualC) 10222 144 = true := by decide +kernel
private theorem dual_step_10078_288 : block (stepOk dualG dualC) 10078 288 = true :=
  block_join (lo := 10078) (a := 144) (b := 144) dual_step_10078_144 dual_step_10222_144
private theorem dual_step_9790_576 : block (stepOk dualG dualC) 9790 576 = true :=
  block_join (lo := 9790) (a := 288) (b := 288) dual_step_9790_288 dual_step_10078_288
private theorem dual_step_9215_1151 : block (stepOk dualG dualC) 9215 1151 = true :=
  block_join (lo := 9215) (a := 575) (b := 576) dual_step_9215_575 dual_step_9790_576
private theorem dual_step_10366_144 : block (stepOk dualG dualC) 10366 144 = true := by decide +kernel
private theorem dual_step_10510_144 : block (stepOk dualG dualC) 10510 144 = true := by decide +kernel
private theorem dual_step_10366_288 : block (stepOk dualG dualC) 10366 288 = true :=
  block_join (lo := 10366) (a := 144) (b := 144) dual_step_10366_144 dual_step_10510_144
private theorem dual_step_10654_144 : block (stepOk dualG dualC) 10654 144 = true := by decide +kernel
private theorem dual_step_10798_144 : block (stepOk dualG dualC) 10798 144 = true := by decide +kernel
private theorem dual_step_10654_288 : block (stepOk dualG dualC) 10654 288 = true :=
  block_join (lo := 10654) (a := 144) (b := 144) dual_step_10654_144 dual_step_10798_144
private theorem dual_step_10366_576 : block (stepOk dualG dualC) 10366 576 = true :=
  block_join (lo := 10366) (a := 288) (b := 288) dual_step_10366_288 dual_step_10654_288
private theorem dual_step_10942_144 : block (stepOk dualG dualC) 10942 144 = true := by decide +kernel
private theorem dual_step_11086_144 : block (stepOk dualG dualC) 11086 144 = true := by decide +kernel
private theorem dual_step_10942_288 : block (stepOk dualG dualC) 10942 288 = true :=
  block_join (lo := 10942) (a := 144) (b := 144) dual_step_10942_144 dual_step_11086_144
private theorem dual_step_11230_144 : block (stepOk dualG dualC) 11230 144 = true := by decide +kernel
private theorem dual_step_11374_144 : block (stepOk dualG dualC) 11374 144 = true := by decide +kernel
private theorem dual_step_11230_288 : block (stepOk dualG dualC) 11230 288 = true :=
  block_join (lo := 11230) (a := 144) (b := 144) dual_step_11230_144 dual_step_11374_144
private theorem dual_step_10942_576 : block (stepOk dualG dualC) 10942 576 = true :=
  block_join (lo := 10942) (a := 288) (b := 288) dual_step_10942_288 dual_step_11230_288
private theorem dual_step_10366_1152 : block (stepOk dualG dualC) 10366 1152 = true :=
  block_join (lo := 10366) (a := 576) (b := 576) dual_step_10366_576 dual_step_10942_576
private theorem dual_step_9215_2303 : block (stepOk dualG dualC) 9215 2303 = true :=
  block_join (lo := 9215) (a := 1151) (b := 1152) dual_step_9215_1151 dual_step_10366_1152
private theorem dual_step_11518_144 : block (stepOk dualG dualC) 11518 144 = true := by decide +kernel
private theorem dual_step_11662_144 : block (stepOk dualG dualC) 11662 144 = true := by decide +kernel
private theorem dual_step_11518_288 : block (stepOk dualG dualC) 11518 288 = true :=
  block_join (lo := 11518) (a := 144) (b := 144) dual_step_11518_144 dual_step_11662_144
private theorem dual_step_11806_144 : block (stepOk dualG dualC) 11806 144 = true := by decide +kernel
private theorem dual_step_11950_144 : block (stepOk dualG dualC) 11950 144 = true := by decide +kernel
private theorem dual_step_11806_288 : block (stepOk dualG dualC) 11806 288 = true :=
  block_join (lo := 11806) (a := 144) (b := 144) dual_step_11806_144 dual_step_11950_144
private theorem dual_step_11518_576 : block (stepOk dualG dualC) 11518 576 = true :=
  block_join (lo := 11518) (a := 288) (b := 288) dual_step_11518_288 dual_step_11806_288
private theorem dual_step_12094_144 : block (stepOk dualG dualC) 12094 144 = true := by decide +kernel
private theorem dual_step_12238_144 : block (stepOk dualG dualC) 12238 144 = true := by decide +kernel
private theorem dual_step_12094_288 : block (stepOk dualG dualC) 12094 288 = true :=
  block_join (lo := 12094) (a := 144) (b := 144) dual_step_12094_144 dual_step_12238_144
private theorem dual_step_12382_144 : block (stepOk dualG dualC) 12382 144 = true := by decide +kernel
private theorem dual_step_12526_144 : block (stepOk dualG dualC) 12526 144 = true := by decide +kernel
private theorem dual_step_12382_288 : block (stepOk dualG dualC) 12382 288 = true :=
  block_join (lo := 12382) (a := 144) (b := 144) dual_step_12382_144 dual_step_12526_144
private theorem dual_step_12094_576 : block (stepOk dualG dualC) 12094 576 = true :=
  block_join (lo := 12094) (a := 288) (b := 288) dual_step_12094_288 dual_step_12382_288
private theorem dual_step_11518_1152 : block (stepOk dualG dualC) 11518 1152 = true :=
  block_join (lo := 11518) (a := 576) (b := 576) dual_step_11518_576 dual_step_12094_576
private theorem dual_step_12670_144 : block (stepOk dualG dualC) 12670 144 = true := by decide +kernel
private theorem dual_step_12814_144 : block (stepOk dualG dualC) 12814 144 = true := by decide +kernel
private theorem dual_step_12670_288 : block (stepOk dualG dualC) 12670 288 = true :=
  block_join (lo := 12670) (a := 144) (b := 144) dual_step_12670_144 dual_step_12814_144
private theorem dual_step_12958_144 : block (stepOk dualG dualC) 12958 144 = true := by decide +kernel
private theorem dual_step_13102_144 : block (stepOk dualG dualC) 13102 144 = true := by decide +kernel
private theorem dual_step_12958_288 : block (stepOk dualG dualC) 12958 288 = true :=
  block_join (lo := 12958) (a := 144) (b := 144) dual_step_12958_144 dual_step_13102_144
private theorem dual_step_12670_576 : block (stepOk dualG dualC) 12670 576 = true :=
  block_join (lo := 12670) (a := 288) (b := 288) dual_step_12670_288 dual_step_12958_288
private theorem dual_step_13246_144 : block (stepOk dualG dualC) 13246 144 = true := by decide +kernel
private theorem dual_step_13390_144 : block (stepOk dualG dualC) 13390 144 = true := by decide +kernel
private theorem dual_step_13246_288 : block (stepOk dualG dualC) 13246 288 = true :=
  block_join (lo := 13246) (a := 144) (b := 144) dual_step_13246_144 dual_step_13390_144
private theorem dual_step_13534_144 : block (stepOk dualG dualC) 13534 144 = true := by decide +kernel
private theorem dual_step_13678_144 : block (stepOk dualG dualC) 13678 144 = true := by decide +kernel
private theorem dual_step_13534_288 : block (stepOk dualG dualC) 13534 288 = true :=
  block_join (lo := 13534) (a := 144) (b := 144) dual_step_13534_144 dual_step_13678_144
private theorem dual_step_13246_576 : block (stepOk dualG dualC) 13246 576 = true :=
  block_join (lo := 13246) (a := 288) (b := 288) dual_step_13246_288 dual_step_13534_288
private theorem dual_step_12670_1152 : block (stepOk dualG dualC) 12670 1152 = true :=
  block_join (lo := 12670) (a := 576) (b := 576) dual_step_12670_576 dual_step_13246_576
private theorem dual_step_11518_2304 : block (stepOk dualG dualC) 11518 2304 = true :=
  block_join (lo := 11518) (a := 1152) (b := 1152) dual_step_11518_1152 dual_step_12670_1152
private theorem dual_step_9215_4607 : block (stepOk dualG dualC) 9215 4607 = true :=
  block_join (lo := 9215) (a := 2303) (b := 2304) dual_step_9215_2303 dual_step_11518_2304
private theorem dual_step_13822_144 : block (stepOk dualG dualC) 13822 144 = true := by decide +kernel
private theorem dual_step_13966_144 : block (stepOk dualG dualC) 13966 144 = true := by decide +kernel
private theorem dual_step_13822_288 : block (stepOk dualG dualC) 13822 288 = true :=
  block_join (lo := 13822) (a := 144) (b := 144) dual_step_13822_144 dual_step_13966_144
private theorem dual_step_14110_144 : block (stepOk dualG dualC) 14110 144 = true := by decide +kernel
private theorem dual_step_14254_144 : block (stepOk dualG dualC) 14254 144 = true := by decide +kernel
private theorem dual_step_14110_288 : block (stepOk dualG dualC) 14110 288 = true :=
  block_join (lo := 14110) (a := 144) (b := 144) dual_step_14110_144 dual_step_14254_144
private theorem dual_step_13822_576 : block (stepOk dualG dualC) 13822 576 = true :=
  block_join (lo := 13822) (a := 288) (b := 288) dual_step_13822_288 dual_step_14110_288
private theorem dual_step_14398_144 : block (stepOk dualG dualC) 14398 144 = true := by decide +kernel
private theorem dual_step_14542_144 : block (stepOk dualG dualC) 14542 144 = true := by decide +kernel
private theorem dual_step_14398_288 : block (stepOk dualG dualC) 14398 288 = true :=
  block_join (lo := 14398) (a := 144) (b := 144) dual_step_14398_144 dual_step_14542_144
private theorem dual_step_14686_144 : block (stepOk dualG dualC) 14686 144 = true := by decide +kernel
private theorem dual_step_14830_144 : block (stepOk dualG dualC) 14830 144 = true := by decide +kernel
private theorem dual_step_14686_288 : block (stepOk dualG dualC) 14686 288 = true :=
  block_join (lo := 14686) (a := 144) (b := 144) dual_step_14686_144 dual_step_14830_144
private theorem dual_step_14398_576 : block (stepOk dualG dualC) 14398 576 = true :=
  block_join (lo := 14398) (a := 288) (b := 288) dual_step_14398_288 dual_step_14686_288
private theorem dual_step_13822_1152 : block (stepOk dualG dualC) 13822 1152 = true :=
  block_join (lo := 13822) (a := 576) (b := 576) dual_step_13822_576 dual_step_14398_576
private theorem dual_step_14974_144 : block (stepOk dualG dualC) 14974 144 = true := by decide +kernel
private theorem dual_step_15118_144 : block (stepOk dualG dualC) 15118 144 = true := by decide +kernel
private theorem dual_step_14974_288 : block (stepOk dualG dualC) 14974 288 = true :=
  block_join (lo := 14974) (a := 144) (b := 144) dual_step_14974_144 dual_step_15118_144
private theorem dual_step_15262_144 : block (stepOk dualG dualC) 15262 144 = true := by decide +kernel
private theorem dual_step_15406_144 : block (stepOk dualG dualC) 15406 144 = true := by decide +kernel
private theorem dual_step_15262_288 : block (stepOk dualG dualC) 15262 288 = true :=
  block_join (lo := 15262) (a := 144) (b := 144) dual_step_15262_144 dual_step_15406_144
private theorem dual_step_14974_576 : block (stepOk dualG dualC) 14974 576 = true :=
  block_join (lo := 14974) (a := 288) (b := 288) dual_step_14974_288 dual_step_15262_288
private theorem dual_step_15550_144 : block (stepOk dualG dualC) 15550 144 = true := by decide +kernel
private theorem dual_step_15694_144 : block (stepOk dualG dualC) 15694 144 = true := by decide +kernel
private theorem dual_step_15550_288 : block (stepOk dualG dualC) 15550 288 = true :=
  block_join (lo := 15550) (a := 144) (b := 144) dual_step_15550_144 dual_step_15694_144
private theorem dual_step_15838_144 : block (stepOk dualG dualC) 15838 144 = true := by decide +kernel
private theorem dual_step_15982_144 : block (stepOk dualG dualC) 15982 144 = true := by decide +kernel
private theorem dual_step_15838_288 : block (stepOk dualG dualC) 15838 288 = true :=
  block_join (lo := 15838) (a := 144) (b := 144) dual_step_15838_144 dual_step_15982_144
private theorem dual_step_15550_576 : block (stepOk dualG dualC) 15550 576 = true :=
  block_join (lo := 15550) (a := 288) (b := 288) dual_step_15550_288 dual_step_15838_288
private theorem dual_step_14974_1152 : block (stepOk dualG dualC) 14974 1152 = true :=
  block_join (lo := 14974) (a := 576) (b := 576) dual_step_14974_576 dual_step_15550_576
private theorem dual_step_13822_2304 : block (stepOk dualG dualC) 13822 2304 = true :=
  block_join (lo := 13822) (a := 1152) (b := 1152) dual_step_13822_1152 dual_step_14974_1152
private theorem dual_step_16126_144 : block (stepOk dualG dualC) 16126 144 = true := by decide +kernel
private theorem dual_step_16270_144 : block (stepOk dualG dualC) 16270 144 = true := by decide +kernel
private theorem dual_step_16126_288 : block (stepOk dualG dualC) 16126 288 = true :=
  block_join (lo := 16126) (a := 144) (b := 144) dual_step_16126_144 dual_step_16270_144
private theorem dual_step_16414_144 : block (stepOk dualG dualC) 16414 144 = true := by decide +kernel
private theorem dual_step_16558_144 : block (stepOk dualG dualC) 16558 144 = true := by decide +kernel
private theorem dual_step_16414_288 : block (stepOk dualG dualC) 16414 288 = true :=
  block_join (lo := 16414) (a := 144) (b := 144) dual_step_16414_144 dual_step_16558_144
private theorem dual_step_16126_576 : block (stepOk dualG dualC) 16126 576 = true :=
  block_join (lo := 16126) (a := 288) (b := 288) dual_step_16126_288 dual_step_16414_288
private theorem dual_step_16702_144 : block (stepOk dualG dualC) 16702 144 = true := by decide +kernel
private theorem dual_step_16846_144 : block (stepOk dualG dualC) 16846 144 = true := by decide +kernel
private theorem dual_step_16702_288 : block (stepOk dualG dualC) 16702 288 = true :=
  block_join (lo := 16702) (a := 144) (b := 144) dual_step_16702_144 dual_step_16846_144
private theorem dual_step_16990_144 : block (stepOk dualG dualC) 16990 144 = true := by decide +kernel
private theorem dual_step_17134_144 : block (stepOk dualG dualC) 17134 144 = true := by decide +kernel
private theorem dual_step_16990_288 : block (stepOk dualG dualC) 16990 288 = true :=
  block_join (lo := 16990) (a := 144) (b := 144) dual_step_16990_144 dual_step_17134_144
private theorem dual_step_16702_576 : block (stepOk dualG dualC) 16702 576 = true :=
  block_join (lo := 16702) (a := 288) (b := 288) dual_step_16702_288 dual_step_16990_288
private theorem dual_step_16126_1152 : block (stepOk dualG dualC) 16126 1152 = true :=
  block_join (lo := 16126) (a := 576) (b := 576) dual_step_16126_576 dual_step_16702_576
private theorem dual_step_17278_144 : block (stepOk dualG dualC) 17278 144 = true := by decide +kernel
private theorem dual_step_17422_144 : block (stepOk dualG dualC) 17422 144 = true := by decide +kernel
private theorem dual_step_17278_288 : block (stepOk dualG dualC) 17278 288 = true :=
  block_join (lo := 17278) (a := 144) (b := 144) dual_step_17278_144 dual_step_17422_144
private theorem dual_step_17566_144 : block (stepOk dualG dualC) 17566 144 = true := by decide +kernel
private theorem dual_step_17710_144 : block (stepOk dualG dualC) 17710 144 = true := by decide +kernel
private theorem dual_step_17566_288 : block (stepOk dualG dualC) 17566 288 = true :=
  block_join (lo := 17566) (a := 144) (b := 144) dual_step_17566_144 dual_step_17710_144
private theorem dual_step_17278_576 : block (stepOk dualG dualC) 17278 576 = true :=
  block_join (lo := 17278) (a := 288) (b := 288) dual_step_17278_288 dual_step_17566_288
private theorem dual_step_17854_144 : block (stepOk dualG dualC) 17854 144 = true := by decide +kernel
private theorem dual_step_17998_144 : block (stepOk dualG dualC) 17998 144 = true := by decide +kernel
private theorem dual_step_17854_288 : block (stepOk dualG dualC) 17854 288 = true :=
  block_join (lo := 17854) (a := 144) (b := 144) dual_step_17854_144 dual_step_17998_144
private theorem dual_step_18142_144 : block (stepOk dualG dualC) 18142 144 = true := by decide +kernel
private theorem dual_step_18286_144 : block (stepOk dualG dualC) 18286 144 = true := by decide +kernel
private theorem dual_step_18142_288 : block (stepOk dualG dualC) 18142 288 = true :=
  block_join (lo := 18142) (a := 144) (b := 144) dual_step_18142_144 dual_step_18286_144
private theorem dual_step_17854_576 : block (stepOk dualG dualC) 17854 576 = true :=
  block_join (lo := 17854) (a := 288) (b := 288) dual_step_17854_288 dual_step_18142_288
private theorem dual_step_17278_1152 : block (stepOk dualG dualC) 17278 1152 = true :=
  block_join (lo := 17278) (a := 576) (b := 576) dual_step_17278_576 dual_step_17854_576
private theorem dual_step_16126_2304 : block (stepOk dualG dualC) 16126 2304 = true :=
  block_join (lo := 16126) (a := 1152) (b := 1152) dual_step_16126_1152 dual_step_17278_1152
private theorem dual_step_13822_4608 : block (stepOk dualG dualC) 13822 4608 = true :=
  block_join (lo := 13822) (a := 2304) (b := 2304) dual_step_13822_2304 dual_step_16126_2304
private theorem dual_step_9215_9215 : block (stepOk dualG dualC) 9215 9215 = true :=
  block_join (lo := 9215) (a := 4607) (b := 4608) dual_step_9215_4607 dual_step_13822_4608
private theorem dual_step_0_18430 : block (stepOk dualG dualC) 0 18430 = true :=
  block_join (lo := 0) (a := 9215) (b := 9215) dual_step_0_9215 dual_step_9215_9215

theorem dual_step : ∀ u, (stepOk dualG dualC) u = true := all_checked dual_step_0_18430

end TensorFrontiers.TR10.Cubic.Instance

module

public import TensorFrontiers.TR10.Cubic.Instance.Values
public import TensorFrontiers.TR10.Cubic.Upper.Check.Terms

/-! Signed periods on the five marked rings and the exterior trilinear pairing. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


private theorem cup_0_143 : subtotal (Upper.Check.cupTerm face fInt) 0 143 = 0 := by decide +kernel
private theorem cup_143_144 : subtotal (Upper.Check.cupTerm face fInt) 143 144 = 0 := by decide +kernel
private theorem cup_0_287 : subtotal (Upper.Check.cupTerm face fInt) 0 287 = 0 :=
  subtotal_join (lo := 0) (a := 143) (b := 144) cup_0_143 cup_143_144
private theorem cup_287_144 : subtotal (Upper.Check.cupTerm face fInt) 287 144 = 0 := by decide +kernel
private theorem cup_431_144 : subtotal (Upper.Check.cupTerm face fInt) 431 144 = 0 := by decide +kernel
private theorem cup_287_288 : subtotal (Upper.Check.cupTerm face fInt) 287 288 = 0 :=
  subtotal_join (lo := 287) (a := 144) (b := 144) cup_287_144 cup_431_144
private theorem cup_0_575 : subtotal (Upper.Check.cupTerm face fInt) 0 575 = 0 :=
  subtotal_join (lo := 0) (a := 287) (b := 288) cup_0_287 cup_287_288
private theorem cup_575_144 : subtotal (Upper.Check.cupTerm face fInt) 575 144 = 0 := by decide +kernel
private theorem cup_719_144 : subtotal (Upper.Check.cupTerm face fInt) 719 144 = 0 := by decide +kernel
private theorem cup_575_288 : subtotal (Upper.Check.cupTerm face fInt) 575 288 = 0 :=
  subtotal_join (lo := 575) (a := 144) (b := 144) cup_575_144 cup_719_144
private theorem cup_863_144 : subtotal (Upper.Check.cupTerm face fInt) 863 144 = 0 := by decide +kernel
private theorem cup_1007_144 : subtotal (Upper.Check.cupTerm face fInt) 1007 144 = 0 := by decide +kernel
private theorem cup_863_288 : subtotal (Upper.Check.cupTerm face fInt) 863 288 = 0 :=
  subtotal_join (lo := 863) (a := 144) (b := 144) cup_863_144 cup_1007_144
private theorem cup_575_576 : subtotal (Upper.Check.cupTerm face fInt) 575 576 = 0 :=
  subtotal_join (lo := 575) (a := 288) (b := 288) cup_575_288 cup_863_288
private theorem cup_0_1151 : subtotal (Upper.Check.cupTerm face fInt) 0 1151 = 0 :=
  subtotal_join (lo := 0) (a := 575) (b := 576) cup_0_575 cup_575_576
private theorem cup_1151_144 : subtotal (Upper.Check.cupTerm face fInt) 1151 144 = 0 := by decide +kernel
private theorem cup_1295_144 : subtotal (Upper.Check.cupTerm face fInt) 1295 144 = 0 := by decide +kernel
private theorem cup_1151_288 : subtotal (Upper.Check.cupTerm face fInt) 1151 288 = 0 :=
  subtotal_join (lo := 1151) (a := 144) (b := 144) cup_1151_144 cup_1295_144
private theorem cup_1439_144 : subtotal (Upper.Check.cupTerm face fInt) 1439 144 = 1 := by decide +kernel
private theorem cup_1583_144 : subtotal (Upper.Check.cupTerm face fInt) 1583 144 = -2 := by decide +kernel
private theorem cup_1439_288 : subtotal (Upper.Check.cupTerm face fInt) 1439 288 = -1 :=
  subtotal_join (lo := 1439) (a := 144) (b := 144) cup_1439_144 cup_1583_144
private theorem cup_1151_576 : subtotal (Upper.Check.cupTerm face fInt) 1151 576 = -1 :=
  subtotal_join (lo := 1151) (a := 288) (b := 288) cup_1151_288 cup_1439_288
private theorem cup_1727_144 : subtotal (Upper.Check.cupTerm face fInt) 1727 144 = 0 := by decide +kernel
private theorem cup_1871_144 : subtotal (Upper.Check.cupTerm face fInt) 1871 144 = 0 := by decide +kernel
private theorem cup_1727_288 : subtotal (Upper.Check.cupTerm face fInt) 1727 288 = 0 :=
  subtotal_join (lo := 1727) (a := 144) (b := 144) cup_1727_144 cup_1871_144
private theorem cup_2015_144 : subtotal (Upper.Check.cupTerm face fInt) 2015 144 = -1 := by decide +kernel
private theorem cup_2159_144 : subtotal (Upper.Check.cupTerm face fInt) 2159 144 = 0 := by decide +kernel
private theorem cup_2015_288 : subtotal (Upper.Check.cupTerm face fInt) 2015 288 = -1 :=
  subtotal_join (lo := 2015) (a := 144) (b := 144) cup_2015_144 cup_2159_144
private theorem cup_1727_576 : subtotal (Upper.Check.cupTerm face fInt) 1727 576 = -1 :=
  subtotal_join (lo := 1727) (a := 288) (b := 288) cup_1727_288 cup_2015_288
private theorem cup_1151_1152 : subtotal (Upper.Check.cupTerm face fInt) 1151 1152 = -2 :=
  subtotal_join (lo := 1151) (a := 576) (b := 576) cup_1151_576 cup_1727_576
private theorem cup_0_2303 : subtotal (Upper.Check.cupTerm face fInt) 0 2303 = -2 :=
  subtotal_join (lo := 0) (a := 1151) (b := 1152) cup_0_1151 cup_1151_1152
private theorem cup_2303_144 : subtotal (Upper.Check.cupTerm face fInt) 2303 144 = 0 := by decide +kernel
private theorem cup_2447_144 : subtotal (Upper.Check.cupTerm face fInt) 2447 144 = 0 := by decide +kernel
private theorem cup_2303_288 : subtotal (Upper.Check.cupTerm face fInt) 2303 288 = 0 :=
  subtotal_join (lo := 2303) (a := 144) (b := 144) cup_2303_144 cup_2447_144
private theorem cup_2591_144 : subtotal (Upper.Check.cupTerm face fInt) 2591 144 = 0 := by decide +kernel
private theorem cup_2735_144 : subtotal (Upper.Check.cupTerm face fInt) 2735 144 = 0 := by decide +kernel
private theorem cup_2591_288 : subtotal (Upper.Check.cupTerm face fInt) 2591 288 = 0 :=
  subtotal_join (lo := 2591) (a := 144) (b := 144) cup_2591_144 cup_2735_144
private theorem cup_2303_576 : subtotal (Upper.Check.cupTerm face fInt) 2303 576 = 0 :=
  subtotal_join (lo := 2303) (a := 288) (b := 288) cup_2303_288 cup_2591_288
private theorem cup_2879_144 : subtotal (Upper.Check.cupTerm face fInt) 2879 144 = 0 := by decide +kernel
private theorem cup_3023_144 : subtotal (Upper.Check.cupTerm face fInt) 3023 144 = 0 := by decide +kernel
private theorem cup_2879_288 : subtotal (Upper.Check.cupTerm face fInt) 2879 288 = 0 :=
  subtotal_join (lo := 2879) (a := 144) (b := 144) cup_2879_144 cup_3023_144
private theorem cup_3167_144 : subtotal (Upper.Check.cupTerm face fInt) 3167 144 = 0 := by decide +kernel
private theorem cup_3311_144 : subtotal (Upper.Check.cupTerm face fInt) 3311 144 = 0 := by decide +kernel
private theorem cup_3167_288 : subtotal (Upper.Check.cupTerm face fInt) 3167 288 = 0 :=
  subtotal_join (lo := 3167) (a := 144) (b := 144) cup_3167_144 cup_3311_144
private theorem cup_2879_576 : subtotal (Upper.Check.cupTerm face fInt) 2879 576 = 0 :=
  subtotal_join (lo := 2879) (a := 288) (b := 288) cup_2879_288 cup_3167_288
private theorem cup_2303_1152 : subtotal (Upper.Check.cupTerm face fInt) 2303 1152 = 0 :=
  subtotal_join (lo := 2303) (a := 576) (b := 576) cup_2303_576 cup_2879_576
private theorem cup_3455_144 : subtotal (Upper.Check.cupTerm face fInt) 3455 144 = 0 := by decide +kernel
private theorem cup_3599_144 : subtotal (Upper.Check.cupTerm face fInt) 3599 144 = 0 := by decide +kernel
private theorem cup_3455_288 : subtotal (Upper.Check.cupTerm face fInt) 3455 288 = 0 :=
  subtotal_join (lo := 3455) (a := 144) (b := 144) cup_3455_144 cup_3599_144
private theorem cup_3743_144 : subtotal (Upper.Check.cupTerm face fInt) 3743 144 = 0 := by decide +kernel
private theorem cup_3887_144 : subtotal (Upper.Check.cupTerm face fInt) 3887 144 = 0 := by decide +kernel
private theorem cup_3743_288 : subtotal (Upper.Check.cupTerm face fInt) 3743 288 = 0 :=
  subtotal_join (lo := 3743) (a := 144) (b := 144) cup_3743_144 cup_3887_144
private theorem cup_3455_576 : subtotal (Upper.Check.cupTerm face fInt) 3455 576 = 0 :=
  subtotal_join (lo := 3455) (a := 288) (b := 288) cup_3455_288 cup_3743_288
private theorem cup_4031_144 : subtotal (Upper.Check.cupTerm face fInt) 4031 144 = 0 := by decide +kernel
private theorem cup_4175_144 : subtotal (Upper.Check.cupTerm face fInt) 4175 144 = 0 := by decide +kernel
private theorem cup_4031_288 : subtotal (Upper.Check.cupTerm face fInt) 4031 288 = 0 :=
  subtotal_join (lo := 4031) (a := 144) (b := 144) cup_4031_144 cup_4175_144
private theorem cup_4319_144 : subtotal (Upper.Check.cupTerm face fInt) 4319 144 = 0 := by decide +kernel
private theorem cup_4463_144 : subtotal (Upper.Check.cupTerm face fInt) 4463 144 = 1 := by decide +kernel
private theorem cup_4319_288 : subtotal (Upper.Check.cupTerm face fInt) 4319 288 = 1 :=
  subtotal_join (lo := 4319) (a := 144) (b := 144) cup_4319_144 cup_4463_144
private theorem cup_4031_576 : subtotal (Upper.Check.cupTerm face fInt) 4031 576 = 1 :=
  subtotal_join (lo := 4031) (a := 288) (b := 288) cup_4031_288 cup_4319_288
private theorem cup_3455_1152 : subtotal (Upper.Check.cupTerm face fInt) 3455 1152 = 1 :=
  subtotal_join (lo := 3455) (a := 576) (b := 576) cup_3455_576 cup_4031_576
private theorem cup_2303_2304 : subtotal (Upper.Check.cupTerm face fInt) 2303 2304 = 1 :=
  subtotal_join (lo := 2303) (a := 1152) (b := 1152) cup_2303_1152 cup_3455_1152
private theorem cup_0_4607 : subtotal (Upper.Check.cupTerm face fInt) 0 4607 = -1 :=
  subtotal_join (lo := 0) (a := 2303) (b := 2304) cup_0_2303 cup_2303_2304
private theorem cup_4607_144 : subtotal (Upper.Check.cupTerm face fInt) 4607 144 = 0 := by decide +kernel
private theorem cup_4751_144 : subtotal (Upper.Check.cupTerm face fInt) 4751 144 = -2 := by decide +kernel
private theorem cup_4607_288 : subtotal (Upper.Check.cupTerm face fInt) 4607 288 = -2 :=
  subtotal_join (lo := 4607) (a := 144) (b := 144) cup_4607_144 cup_4751_144
private theorem cup_4895_144 : subtotal (Upper.Check.cupTerm face fInt) 4895 144 = -1 := by decide +kernel
private theorem cup_5039_144 : subtotal (Upper.Check.cupTerm face fInt) 5039 144 = 0 := by decide +kernel
private theorem cup_4895_288 : subtotal (Upper.Check.cupTerm face fInt) 4895 288 = -1 :=
  subtotal_join (lo := 4895) (a := 144) (b := 144) cup_4895_144 cup_5039_144
private theorem cup_4607_576 : subtotal (Upper.Check.cupTerm face fInt) 4607 576 = -3 :=
  subtotal_join (lo := 4607) (a := 288) (b := 288) cup_4607_288 cup_4895_288
private theorem cup_5183_144 : subtotal (Upper.Check.cupTerm face fInt) 5183 144 = -1 := by decide +kernel
private theorem cup_5327_144 : subtotal (Upper.Check.cupTerm face fInt) 5327 144 = 0 := by decide +kernel
private theorem cup_5183_288 : subtotal (Upper.Check.cupTerm face fInt) 5183 288 = -1 :=
  subtotal_join (lo := 5183) (a := 144) (b := 144) cup_5183_144 cup_5327_144
private theorem cup_5471_144 : subtotal (Upper.Check.cupTerm face fInt) 5471 144 = 0 := by decide +kernel
private theorem cup_5615_144 : subtotal (Upper.Check.cupTerm face fInt) 5615 144 = 0 := by decide +kernel
private theorem cup_5471_288 : subtotal (Upper.Check.cupTerm face fInt) 5471 288 = 0 :=
  subtotal_join (lo := 5471) (a := 144) (b := 144) cup_5471_144 cup_5615_144
private theorem cup_5183_576 : subtotal (Upper.Check.cupTerm face fInt) 5183 576 = -1 :=
  subtotal_join (lo := 5183) (a := 288) (b := 288) cup_5183_288 cup_5471_288
private theorem cup_4607_1152 : subtotal (Upper.Check.cupTerm face fInt) 4607 1152 = -4 :=
  subtotal_join (lo := 4607) (a := 576) (b := 576) cup_4607_576 cup_5183_576
private theorem cup_5759_144 : subtotal (Upper.Check.cupTerm face fInt) 5759 144 = 0 := by decide +kernel
private theorem cup_5903_144 : subtotal (Upper.Check.cupTerm face fInt) 5903 144 = -1 := by decide +kernel
private theorem cup_5759_288 : subtotal (Upper.Check.cupTerm face fInt) 5759 288 = -1 :=
  subtotal_join (lo := 5759) (a := 144) (b := 144) cup_5759_144 cup_5903_144
private theorem cup_6047_144 : subtotal (Upper.Check.cupTerm face fInt) 6047 144 = 1 := by decide +kernel
private theorem cup_6191_144 : subtotal (Upper.Check.cupTerm face fInt) 6191 144 = 0 := by decide +kernel
private theorem cup_6047_288 : subtotal (Upper.Check.cupTerm face fInt) 6047 288 = 1 :=
  subtotal_join (lo := 6047) (a := 144) (b := 144) cup_6047_144 cup_6191_144
private theorem cup_5759_576 : subtotal (Upper.Check.cupTerm face fInt) 5759 576 = 0 :=
  subtotal_join (lo := 5759) (a := 288) (b := 288) cup_5759_288 cup_6047_288
private theorem cup_6335_144 : subtotal (Upper.Check.cupTerm face fInt) 6335 144 = 2 := by decide +kernel
private theorem cup_6479_144 : subtotal (Upper.Check.cupTerm face fInt) 6479 144 = 0 := by decide +kernel
private theorem cup_6335_288 : subtotal (Upper.Check.cupTerm face fInt) 6335 288 = 2 :=
  subtotal_join (lo := 6335) (a := 144) (b := 144) cup_6335_144 cup_6479_144
private theorem cup_6623_144 : subtotal (Upper.Check.cupTerm face fInt) 6623 144 = 1 := by decide +kernel
private theorem cup_6767_144 : subtotal (Upper.Check.cupTerm face fInt) 6767 144 = -3 := by decide +kernel
private theorem cup_6623_288 : subtotal (Upper.Check.cupTerm face fInt) 6623 288 = -2 :=
  subtotal_join (lo := 6623) (a := 144) (b := 144) cup_6623_144 cup_6767_144
private theorem cup_6335_576 : subtotal (Upper.Check.cupTerm face fInt) 6335 576 = 0 :=
  subtotal_join (lo := 6335) (a := 288) (b := 288) cup_6335_288 cup_6623_288
private theorem cup_5759_1152 : subtotal (Upper.Check.cupTerm face fInt) 5759 1152 = 0 :=
  subtotal_join (lo := 5759) (a := 576) (b := 576) cup_5759_576 cup_6335_576
private theorem cup_4607_2304 : subtotal (Upper.Check.cupTerm face fInt) 4607 2304 = -4 :=
  subtotal_join (lo := 4607) (a := 1152) (b := 1152) cup_4607_1152 cup_5759_1152
private theorem cup_6911_144 : subtotal (Upper.Check.cupTerm face fInt) 6911 144 = 1 := by decide +kernel
private theorem cup_7055_144 : subtotal (Upper.Check.cupTerm face fInt) 7055 144 = -1 := by decide +kernel
private theorem cup_6911_288 : subtotal (Upper.Check.cupTerm face fInt) 6911 288 = 0 :=
  subtotal_join (lo := 6911) (a := 144) (b := 144) cup_6911_144 cup_7055_144
private theorem cup_7199_144 : subtotal (Upper.Check.cupTerm face fInt) 7199 144 = 0 := by decide +kernel
private theorem cup_7343_144 : subtotal (Upper.Check.cupTerm face fInt) 7343 144 = -1 := by decide +kernel
private theorem cup_7199_288 : subtotal (Upper.Check.cupTerm face fInt) 7199 288 = -1 :=
  subtotal_join (lo := 7199) (a := 144) (b := 144) cup_7199_144 cup_7343_144
private theorem cup_6911_576 : subtotal (Upper.Check.cupTerm face fInt) 6911 576 = -1 :=
  subtotal_join (lo := 6911) (a := 288) (b := 288) cup_6911_288 cup_7199_288
private theorem cup_7487_144 : subtotal (Upper.Check.cupTerm face fInt) 7487 144 = -1 := by decide +kernel
private theorem cup_7631_144 : subtotal (Upper.Check.cupTerm face fInt) 7631 144 = 0 := by decide +kernel
private theorem cup_7487_288 : subtotal (Upper.Check.cupTerm face fInt) 7487 288 = -1 :=
  subtotal_join (lo := 7487) (a := 144) (b := 144) cup_7487_144 cup_7631_144
private theorem cup_7775_144 : subtotal (Upper.Check.cupTerm face fInt) 7775 144 = 0 := by decide +kernel
private theorem cup_7919_144 : subtotal (Upper.Check.cupTerm face fInt) 7919 144 = 0 := by decide +kernel
private theorem cup_7775_288 : subtotal (Upper.Check.cupTerm face fInt) 7775 288 = 0 :=
  subtotal_join (lo := 7775) (a := 144) (b := 144) cup_7775_144 cup_7919_144
private theorem cup_7487_576 : subtotal (Upper.Check.cupTerm face fInt) 7487 576 = -1 :=
  subtotal_join (lo := 7487) (a := 288) (b := 288) cup_7487_288 cup_7775_288
private theorem cup_6911_1152 : subtotal (Upper.Check.cupTerm face fInt) 6911 1152 = -2 :=
  subtotal_join (lo := 6911) (a := 576) (b := 576) cup_6911_576 cup_7487_576
private theorem cup_8063_144 : subtotal (Upper.Check.cupTerm face fInt) 8063 144 = 0 := by decide +kernel
private theorem cup_8207_144 : subtotal (Upper.Check.cupTerm face fInt) 8207 144 = 0 := by decide +kernel
private theorem cup_8063_288 : subtotal (Upper.Check.cupTerm face fInt) 8063 288 = 0 :=
  subtotal_join (lo := 8063) (a := 144) (b := 144) cup_8063_144 cup_8207_144
private theorem cup_8351_144 : subtotal (Upper.Check.cupTerm face fInt) 8351 144 = 0 := by decide +kernel
private theorem cup_8495_144 : subtotal (Upper.Check.cupTerm face fInt) 8495 144 = 1 := by decide +kernel
private theorem cup_8351_288 : subtotal (Upper.Check.cupTerm face fInt) 8351 288 = 1 :=
  subtotal_join (lo := 8351) (a := 144) (b := 144) cup_8351_144 cup_8495_144
private theorem cup_8063_576 : subtotal (Upper.Check.cupTerm face fInt) 8063 576 = 1 :=
  subtotal_join (lo := 8063) (a := 288) (b := 288) cup_8063_288 cup_8351_288
private theorem cup_8639_144 : subtotal (Upper.Check.cupTerm face fInt) 8639 144 = 0 := by decide +kernel
private theorem cup_8783_144 : subtotal (Upper.Check.cupTerm face fInt) 8783 144 = 0 := by decide +kernel
private theorem cup_8639_288 : subtotal (Upper.Check.cupTerm face fInt) 8639 288 = 0 :=
  subtotal_join (lo := 8639) (a := 144) (b := 144) cup_8639_144 cup_8783_144
private theorem cup_8927_144 : subtotal (Upper.Check.cupTerm face fInt) 8927 144 = 0 := by decide +kernel
private theorem cup_9071_144 : subtotal (Upper.Check.cupTerm face fInt) 9071 144 = 0 := by decide +kernel
private theorem cup_8927_288 : subtotal (Upper.Check.cupTerm face fInt) 8927 288 = 0 :=
  subtotal_join (lo := 8927) (a := 144) (b := 144) cup_8927_144 cup_9071_144
private theorem cup_8639_576 : subtotal (Upper.Check.cupTerm face fInt) 8639 576 = 0 :=
  subtotal_join (lo := 8639) (a := 288) (b := 288) cup_8639_288 cup_8927_288
private theorem cup_8063_1152 : subtotal (Upper.Check.cupTerm face fInt) 8063 1152 = 1 :=
  subtotal_join (lo := 8063) (a := 576) (b := 576) cup_8063_576 cup_8639_576
private theorem cup_6911_2304 : subtotal (Upper.Check.cupTerm face fInt) 6911 2304 = -1 :=
  subtotal_join (lo := 6911) (a := 1152) (b := 1152) cup_6911_1152 cup_8063_1152
private theorem cup_4607_4608 : subtotal (Upper.Check.cupTerm face fInt) 4607 4608 = -5 :=
  subtotal_join (lo := 4607) (a := 2304) (b := 2304) cup_4607_2304 cup_6911_2304
private theorem cup_0_9215 : subtotal (Upper.Check.cupTerm face fInt) 0 9215 = -6 :=
  subtotal_join (lo := 0) (a := 4607) (b := 4608) cup_0_4607 cup_4607_4608

theorem cup : (∑ u, (Upper.Check.cupTerm face fInt) u) ≠ 0 :=
  ne_of_eq_of_ne (total_checked cup_0_9215) (by decide)

private theorem seam0_0_287 : subtotal (Upper.Check.periodTerm face fInt 0) 0 287 = 1 := by decide +kernel
private theorem seam0_287_288 : subtotal (Upper.Check.periodTerm face fInt 0) 287 288 = 0 := by decide +kernel
private theorem seam0_0_575 : subtotal (Upper.Check.periodTerm face fInt 0) 0 575 = 1 :=
  subtotal_join (lo := 0) (a := 287) (b := 288) seam0_0_287 seam0_287_288
private theorem seam0_575_288 : subtotal (Upper.Check.periodTerm face fInt 0) 575 288 = 0 := by decide +kernel
private theorem seam0_863_288 : subtotal (Upper.Check.periodTerm face fInt 0) 863 288 = 0 := by decide +kernel
private theorem seam0_575_576 : subtotal (Upper.Check.periodTerm face fInt 0) 575 576 = 0 :=
  subtotal_join (lo := 575) (a := 288) (b := 288) seam0_575_288 seam0_863_288
private theorem seam0_0_1151 : subtotal (Upper.Check.periodTerm face fInt 0) 0 1151 = 1 :=
  subtotal_join (lo := 0) (a := 575) (b := 576) seam0_0_575 seam0_575_576
private theorem seam0_1151_288 : subtotal (Upper.Check.periodTerm face fInt 0) 1151 288 = 0 := by decide +kernel
private theorem seam0_1439_288 : subtotal (Upper.Check.periodTerm face fInt 0) 1439 288 = 0 := by decide +kernel
private theorem seam0_1151_576 : subtotal (Upper.Check.periodTerm face fInt 0) 1151 576 = 0 :=
  subtotal_join (lo := 1151) (a := 288) (b := 288) seam0_1151_288 seam0_1439_288
private theorem seam0_1727_288 : subtotal (Upper.Check.periodTerm face fInt 0) 1727 288 = 0 := by decide +kernel
private theorem seam0_2015_288 : subtotal (Upper.Check.periodTerm face fInt 0) 2015 288 = 0 := by decide +kernel
private theorem seam0_1727_576 : subtotal (Upper.Check.periodTerm face fInt 0) 1727 576 = 0 :=
  subtotal_join (lo := 1727) (a := 288) (b := 288) seam0_1727_288 seam0_2015_288
private theorem seam0_1151_1152 : subtotal (Upper.Check.periodTerm face fInt 0) 1151 1152 = 0 :=
  subtotal_join (lo := 1151) (a := 576) (b := 576) seam0_1151_576 seam0_1727_576
private theorem seam0_0_2303 : subtotal (Upper.Check.periodTerm face fInt 0) 0 2303 = 1 :=
  subtotal_join (lo := 0) (a := 1151) (b := 1152) seam0_0_1151 seam0_1151_1152
private theorem seam0_2303_288 : subtotal (Upper.Check.periodTerm face fInt 0) 2303 288 = 0 := by decide +kernel
private theorem seam0_2591_288 : subtotal (Upper.Check.periodTerm face fInt 0) 2591 288 = 0 := by decide +kernel
private theorem seam0_2303_576 : subtotal (Upper.Check.periodTerm face fInt 0) 2303 576 = 0 :=
  subtotal_join (lo := 2303) (a := 288) (b := 288) seam0_2303_288 seam0_2591_288
private theorem seam0_2879_288 : subtotal (Upper.Check.periodTerm face fInt 0) 2879 288 = 0 := by decide +kernel
private theorem seam0_3167_288 : subtotal (Upper.Check.periodTerm face fInt 0) 3167 288 = 0 := by decide +kernel
private theorem seam0_2879_576 : subtotal (Upper.Check.periodTerm face fInt 0) 2879 576 = 0 :=
  subtotal_join (lo := 2879) (a := 288) (b := 288) seam0_2879_288 seam0_3167_288
private theorem seam0_2303_1152 : subtotal (Upper.Check.periodTerm face fInt 0) 2303 1152 = 0 :=
  subtotal_join (lo := 2303) (a := 576) (b := 576) seam0_2303_576 seam0_2879_576
private theorem seam0_3455_288 : subtotal (Upper.Check.periodTerm face fInt 0) 3455 288 = 0 := by decide +kernel
private theorem seam0_3743_288 : subtotal (Upper.Check.periodTerm face fInt 0) 3743 288 = 0 := by decide +kernel
private theorem seam0_3455_576 : subtotal (Upper.Check.periodTerm face fInt 0) 3455 576 = 0 :=
  subtotal_join (lo := 3455) (a := 288) (b := 288) seam0_3455_288 seam0_3743_288
private theorem seam0_4031_288 : subtotal (Upper.Check.periodTerm face fInt 0) 4031 288 = 0 := by decide +kernel
private theorem seam0_4319_288 : subtotal (Upper.Check.periodTerm face fInt 0) 4319 288 = 0 := by decide +kernel
private theorem seam0_4031_576 : subtotal (Upper.Check.periodTerm face fInt 0) 4031 576 = 0 :=
  subtotal_join (lo := 4031) (a := 288) (b := 288) seam0_4031_288 seam0_4319_288
private theorem seam0_3455_1152 : subtotal (Upper.Check.periodTerm face fInt 0) 3455 1152 = 0 :=
  subtotal_join (lo := 3455) (a := 576) (b := 576) seam0_3455_576 seam0_4031_576
private theorem seam0_2303_2304 : subtotal (Upper.Check.periodTerm face fInt 0) 2303 2304 = 0 :=
  subtotal_join (lo := 2303) (a := 1152) (b := 1152) seam0_2303_1152 seam0_3455_1152
private theorem seam0_0_4607 : subtotal (Upper.Check.periodTerm face fInt 0) 0 4607 = 1 :=
  subtotal_join (lo := 0) (a := 2303) (b := 2304) seam0_0_2303 seam0_2303_2304
private theorem seam0_4607_288 : subtotal (Upper.Check.periodTerm face fInt 0) 4607 288 = 0 := by decide +kernel
private theorem seam0_4895_288 : subtotal (Upper.Check.periodTerm face fInt 0) 4895 288 = 0 := by decide +kernel
private theorem seam0_4607_576 : subtotal (Upper.Check.periodTerm face fInt 0) 4607 576 = 0 :=
  subtotal_join (lo := 4607) (a := 288) (b := 288) seam0_4607_288 seam0_4895_288
private theorem seam0_5183_288 : subtotal (Upper.Check.periodTerm face fInt 0) 5183 288 = 0 := by decide +kernel
private theorem seam0_5471_288 : subtotal (Upper.Check.periodTerm face fInt 0) 5471 288 = 0 := by decide +kernel
private theorem seam0_5183_576 : subtotal (Upper.Check.periodTerm face fInt 0) 5183 576 = 0 :=
  subtotal_join (lo := 5183) (a := 288) (b := 288) seam0_5183_288 seam0_5471_288
private theorem seam0_4607_1152 : subtotal (Upper.Check.periodTerm face fInt 0) 4607 1152 = 0 :=
  subtotal_join (lo := 4607) (a := 576) (b := 576) seam0_4607_576 seam0_5183_576
private theorem seam0_5759_288 : subtotal (Upper.Check.periodTerm face fInt 0) 5759 288 = 0 := by decide +kernel
private theorem seam0_6047_288 : subtotal (Upper.Check.periodTerm face fInt 0) 6047 288 = 0 := by decide +kernel
private theorem seam0_5759_576 : subtotal (Upper.Check.periodTerm face fInt 0) 5759 576 = 0 :=
  subtotal_join (lo := 5759) (a := 288) (b := 288) seam0_5759_288 seam0_6047_288
private theorem seam0_6335_288 : subtotal (Upper.Check.periodTerm face fInt 0) 6335 288 = 0 := by decide +kernel
private theorem seam0_6623_288 : subtotal (Upper.Check.periodTerm face fInt 0) 6623 288 = 0 := by decide +kernel
private theorem seam0_6335_576 : subtotal (Upper.Check.periodTerm face fInt 0) 6335 576 = 0 :=
  subtotal_join (lo := 6335) (a := 288) (b := 288) seam0_6335_288 seam0_6623_288
private theorem seam0_5759_1152 : subtotal (Upper.Check.periodTerm face fInt 0) 5759 1152 = 0 :=
  subtotal_join (lo := 5759) (a := 576) (b := 576) seam0_5759_576 seam0_6335_576
private theorem seam0_4607_2304 : subtotal (Upper.Check.periodTerm face fInt 0) 4607 2304 = 0 :=
  subtotal_join (lo := 4607) (a := 1152) (b := 1152) seam0_4607_1152 seam0_5759_1152
private theorem seam0_6911_288 : subtotal (Upper.Check.periodTerm face fInt 0) 6911 288 = 0 := by decide +kernel
private theorem seam0_7199_288 : subtotal (Upper.Check.periodTerm face fInt 0) 7199 288 = 0 := by decide +kernel
private theorem seam0_6911_576 : subtotal (Upper.Check.periodTerm face fInt 0) 6911 576 = 0 :=
  subtotal_join (lo := 6911) (a := 288) (b := 288) seam0_6911_288 seam0_7199_288
private theorem seam0_7487_288 : subtotal (Upper.Check.periodTerm face fInt 0) 7487 288 = 0 := by decide +kernel
private theorem seam0_7775_288 : subtotal (Upper.Check.periodTerm face fInt 0) 7775 288 = 0 := by decide +kernel
private theorem seam0_7487_576 : subtotal (Upper.Check.periodTerm face fInt 0) 7487 576 = 0 :=
  subtotal_join (lo := 7487) (a := 288) (b := 288) seam0_7487_288 seam0_7775_288
private theorem seam0_6911_1152 : subtotal (Upper.Check.periodTerm face fInt 0) 6911 1152 = 0 :=
  subtotal_join (lo := 6911) (a := 576) (b := 576) seam0_6911_576 seam0_7487_576
private theorem seam0_8063_288 : subtotal (Upper.Check.periodTerm face fInt 0) 8063 288 = 0 := by decide +kernel
private theorem seam0_8351_288 : subtotal (Upper.Check.periodTerm face fInt 0) 8351 288 = 0 := by decide +kernel
private theorem seam0_8063_576 : subtotal (Upper.Check.periodTerm face fInt 0) 8063 576 = 0 :=
  subtotal_join (lo := 8063) (a := 288) (b := 288) seam0_8063_288 seam0_8351_288
private theorem seam0_8639_288 : subtotal (Upper.Check.periodTerm face fInt 0) 8639 288 = 0 := by decide +kernel
private theorem seam0_8927_288 : subtotal (Upper.Check.periodTerm face fInt 0) 8927 288 = 0 := by decide +kernel
private theorem seam0_8639_576 : subtotal (Upper.Check.periodTerm face fInt 0) 8639 576 = 0 :=
  subtotal_join (lo := 8639) (a := 288) (b := 288) seam0_8639_288 seam0_8927_288
private theorem seam0_8063_1152 : subtotal (Upper.Check.periodTerm face fInt 0) 8063 1152 = 0 :=
  subtotal_join (lo := 8063) (a := 576) (b := 576) seam0_8063_576 seam0_8639_576
private theorem seam0_6911_2304 : subtotal (Upper.Check.periodTerm face fInt 0) 6911 2304 = 0 :=
  subtotal_join (lo := 6911) (a := 1152) (b := 1152) seam0_6911_1152 seam0_8063_1152
private theorem seam0_4607_4608 : subtotal (Upper.Check.periodTerm face fInt 0) 4607 4608 = 0 :=
  subtotal_join (lo := 4607) (a := 2304) (b := 2304) seam0_4607_2304 seam0_6911_2304
private theorem seam0_0_9215 : subtotal (Upper.Check.periodTerm face fInt 0) 0 9215 = 1 :=
  subtotal_join (lo := 0) (a := 4607) (b := 4608) seam0_0_4607 seam0_4607_4608

theorem seam0 : (∑ u, (Upper.Check.periodTerm face fInt 0) u) ≠ 0 :=
  ne_of_eq_of_ne (total_checked seam0_0_9215) (by decide)

private theorem seam1_0_287 : subtotal (Upper.Check.periodTerm face fInt 1) 0 287 = 1 := by decide +kernel
private theorem seam1_287_288 : subtotal (Upper.Check.periodTerm face fInt 1) 287 288 = 0 := by decide +kernel
private theorem seam1_0_575 : subtotal (Upper.Check.periodTerm face fInt 1) 0 575 = 1 :=
  subtotal_join (lo := 0) (a := 287) (b := 288) seam1_0_287 seam1_287_288
private theorem seam1_575_288 : subtotal (Upper.Check.periodTerm face fInt 1) 575 288 = 0 := by decide +kernel
private theorem seam1_863_288 : subtotal (Upper.Check.periodTerm face fInt 1) 863 288 = 0 := by decide +kernel
private theorem seam1_575_576 : subtotal (Upper.Check.periodTerm face fInt 1) 575 576 = 0 :=
  subtotal_join (lo := 575) (a := 288) (b := 288) seam1_575_288 seam1_863_288
private theorem seam1_0_1151 : subtotal (Upper.Check.periodTerm face fInt 1) 0 1151 = 1 :=
  subtotal_join (lo := 0) (a := 575) (b := 576) seam1_0_575 seam1_575_576
private theorem seam1_1151_288 : subtotal (Upper.Check.periodTerm face fInt 1) 1151 288 = 0 := by decide +kernel
private theorem seam1_1439_288 : subtotal (Upper.Check.periodTerm face fInt 1) 1439 288 = 0 := by decide +kernel
private theorem seam1_1151_576 : subtotal (Upper.Check.periodTerm face fInt 1) 1151 576 = 0 :=
  subtotal_join (lo := 1151) (a := 288) (b := 288) seam1_1151_288 seam1_1439_288
private theorem seam1_1727_288 : subtotal (Upper.Check.periodTerm face fInt 1) 1727 288 = 0 := by decide +kernel
private theorem seam1_2015_288 : subtotal (Upper.Check.periodTerm face fInt 1) 2015 288 = 0 := by decide +kernel
private theorem seam1_1727_576 : subtotal (Upper.Check.periodTerm face fInt 1) 1727 576 = 0 :=
  subtotal_join (lo := 1727) (a := 288) (b := 288) seam1_1727_288 seam1_2015_288
private theorem seam1_1151_1152 : subtotal (Upper.Check.periodTerm face fInt 1) 1151 1152 = 0 :=
  subtotal_join (lo := 1151) (a := 576) (b := 576) seam1_1151_576 seam1_1727_576
private theorem seam1_0_2303 : subtotal (Upper.Check.periodTerm face fInt 1) 0 2303 = 1 :=
  subtotal_join (lo := 0) (a := 1151) (b := 1152) seam1_0_1151 seam1_1151_1152
private theorem seam1_2303_288 : subtotal (Upper.Check.periodTerm face fInt 1) 2303 288 = 0 := by decide +kernel
private theorem seam1_2591_288 : subtotal (Upper.Check.periodTerm face fInt 1) 2591 288 = 0 := by decide +kernel
private theorem seam1_2303_576 : subtotal (Upper.Check.periodTerm face fInt 1) 2303 576 = 0 :=
  subtotal_join (lo := 2303) (a := 288) (b := 288) seam1_2303_288 seam1_2591_288
private theorem seam1_2879_288 : subtotal (Upper.Check.periodTerm face fInt 1) 2879 288 = 0 := by decide +kernel
private theorem seam1_3167_288 : subtotal (Upper.Check.periodTerm face fInt 1) 3167 288 = 0 := by decide +kernel
private theorem seam1_2879_576 : subtotal (Upper.Check.periodTerm face fInt 1) 2879 576 = 0 :=
  subtotal_join (lo := 2879) (a := 288) (b := 288) seam1_2879_288 seam1_3167_288
private theorem seam1_2303_1152 : subtotal (Upper.Check.periodTerm face fInt 1) 2303 1152 = 0 :=
  subtotal_join (lo := 2303) (a := 576) (b := 576) seam1_2303_576 seam1_2879_576
private theorem seam1_3455_288 : subtotal (Upper.Check.periodTerm face fInt 1) 3455 288 = 0 := by decide +kernel
private theorem seam1_3743_288 : subtotal (Upper.Check.periodTerm face fInt 1) 3743 288 = 0 := by decide +kernel
private theorem seam1_3455_576 : subtotal (Upper.Check.periodTerm face fInt 1) 3455 576 = 0 :=
  subtotal_join (lo := 3455) (a := 288) (b := 288) seam1_3455_288 seam1_3743_288
private theorem seam1_4031_288 : subtotal (Upper.Check.periodTerm face fInt 1) 4031 288 = 0 := by decide +kernel
private theorem seam1_4319_288 : subtotal (Upper.Check.periodTerm face fInt 1) 4319 288 = 0 := by decide +kernel
private theorem seam1_4031_576 : subtotal (Upper.Check.periodTerm face fInt 1) 4031 576 = 0 :=
  subtotal_join (lo := 4031) (a := 288) (b := 288) seam1_4031_288 seam1_4319_288
private theorem seam1_3455_1152 : subtotal (Upper.Check.periodTerm face fInt 1) 3455 1152 = 0 :=
  subtotal_join (lo := 3455) (a := 576) (b := 576) seam1_3455_576 seam1_4031_576
private theorem seam1_2303_2304 : subtotal (Upper.Check.periodTerm face fInt 1) 2303 2304 = 0 :=
  subtotal_join (lo := 2303) (a := 1152) (b := 1152) seam1_2303_1152 seam1_3455_1152
private theorem seam1_0_4607 : subtotal (Upper.Check.periodTerm face fInt 1) 0 4607 = 1 :=
  subtotal_join (lo := 0) (a := 2303) (b := 2304) seam1_0_2303 seam1_2303_2304
private theorem seam1_4607_288 : subtotal (Upper.Check.periodTerm face fInt 1) 4607 288 = 0 := by decide +kernel
private theorem seam1_4895_288 : subtotal (Upper.Check.periodTerm face fInt 1) 4895 288 = 0 := by decide +kernel
private theorem seam1_4607_576 : subtotal (Upper.Check.periodTerm face fInt 1) 4607 576 = 0 :=
  subtotal_join (lo := 4607) (a := 288) (b := 288) seam1_4607_288 seam1_4895_288
private theorem seam1_5183_288 : subtotal (Upper.Check.periodTerm face fInt 1) 5183 288 = 0 := by decide +kernel
private theorem seam1_5471_288 : subtotal (Upper.Check.periodTerm face fInt 1) 5471 288 = 0 := by decide +kernel
private theorem seam1_5183_576 : subtotal (Upper.Check.periodTerm face fInt 1) 5183 576 = 0 :=
  subtotal_join (lo := 5183) (a := 288) (b := 288) seam1_5183_288 seam1_5471_288
private theorem seam1_4607_1152 : subtotal (Upper.Check.periodTerm face fInt 1) 4607 1152 = 0 :=
  subtotal_join (lo := 4607) (a := 576) (b := 576) seam1_4607_576 seam1_5183_576
private theorem seam1_5759_288 : subtotal (Upper.Check.periodTerm face fInt 1) 5759 288 = 0 := by decide +kernel
private theorem seam1_6047_288 : subtotal (Upper.Check.periodTerm face fInt 1) 6047 288 = 0 := by decide +kernel
private theorem seam1_5759_576 : subtotal (Upper.Check.periodTerm face fInt 1) 5759 576 = 0 :=
  subtotal_join (lo := 5759) (a := 288) (b := 288) seam1_5759_288 seam1_6047_288
private theorem seam1_6335_288 : subtotal (Upper.Check.periodTerm face fInt 1) 6335 288 = 0 := by decide +kernel
private theorem seam1_6623_288 : subtotal (Upper.Check.periodTerm face fInt 1) 6623 288 = 0 := by decide +kernel
private theorem seam1_6335_576 : subtotal (Upper.Check.periodTerm face fInt 1) 6335 576 = 0 :=
  subtotal_join (lo := 6335) (a := 288) (b := 288) seam1_6335_288 seam1_6623_288
private theorem seam1_5759_1152 : subtotal (Upper.Check.periodTerm face fInt 1) 5759 1152 = 0 :=
  subtotal_join (lo := 5759) (a := 576) (b := 576) seam1_5759_576 seam1_6335_576
private theorem seam1_4607_2304 : subtotal (Upper.Check.periodTerm face fInt 1) 4607 2304 = 0 :=
  subtotal_join (lo := 4607) (a := 1152) (b := 1152) seam1_4607_1152 seam1_5759_1152
private theorem seam1_6911_288 : subtotal (Upper.Check.periodTerm face fInt 1) 6911 288 = 0 := by decide +kernel
private theorem seam1_7199_288 : subtotal (Upper.Check.periodTerm face fInt 1) 7199 288 = 0 := by decide +kernel
private theorem seam1_6911_576 : subtotal (Upper.Check.periodTerm face fInt 1) 6911 576 = 0 :=
  subtotal_join (lo := 6911) (a := 288) (b := 288) seam1_6911_288 seam1_7199_288
private theorem seam1_7487_288 : subtotal (Upper.Check.periodTerm face fInt 1) 7487 288 = 0 := by decide +kernel
private theorem seam1_7775_288 : subtotal (Upper.Check.periodTerm face fInt 1) 7775 288 = 0 := by decide +kernel
private theorem seam1_7487_576 : subtotal (Upper.Check.periodTerm face fInt 1) 7487 576 = 0 :=
  subtotal_join (lo := 7487) (a := 288) (b := 288) seam1_7487_288 seam1_7775_288
private theorem seam1_6911_1152 : subtotal (Upper.Check.periodTerm face fInt 1) 6911 1152 = 0 :=
  subtotal_join (lo := 6911) (a := 576) (b := 576) seam1_6911_576 seam1_7487_576
private theorem seam1_8063_288 : subtotal (Upper.Check.periodTerm face fInt 1) 8063 288 = 0 := by decide +kernel
private theorem seam1_8351_288 : subtotal (Upper.Check.periodTerm face fInt 1) 8351 288 = 0 := by decide +kernel
private theorem seam1_8063_576 : subtotal (Upper.Check.periodTerm face fInt 1) 8063 576 = 0 :=
  subtotal_join (lo := 8063) (a := 288) (b := 288) seam1_8063_288 seam1_8351_288
private theorem seam1_8639_288 : subtotal (Upper.Check.periodTerm face fInt 1) 8639 288 = 0 := by decide +kernel
private theorem seam1_8927_288 : subtotal (Upper.Check.periodTerm face fInt 1) 8927 288 = 0 := by decide +kernel
private theorem seam1_8639_576 : subtotal (Upper.Check.periodTerm face fInt 1) 8639 576 = 0 :=
  subtotal_join (lo := 8639) (a := 288) (b := 288) seam1_8639_288 seam1_8927_288
private theorem seam1_8063_1152 : subtotal (Upper.Check.periodTerm face fInt 1) 8063 1152 = 0 :=
  subtotal_join (lo := 8063) (a := 576) (b := 576) seam1_8063_576 seam1_8639_576
private theorem seam1_6911_2304 : subtotal (Upper.Check.periodTerm face fInt 1) 6911 2304 = 0 :=
  subtotal_join (lo := 6911) (a := 1152) (b := 1152) seam1_6911_1152 seam1_8063_1152
private theorem seam1_4607_4608 : subtotal (Upper.Check.periodTerm face fInt 1) 4607 4608 = 0 :=
  subtotal_join (lo := 4607) (a := 2304) (b := 2304) seam1_4607_2304 seam1_6911_2304
private theorem seam1_0_9215 : subtotal (Upper.Check.periodTerm face fInt 1) 0 9215 = 1 :=
  subtotal_join (lo := 0) (a := 4607) (b := 4608) seam1_0_4607 seam1_4607_4608

theorem seam1 : (∑ u, (Upper.Check.periodTerm face fInt 1) u) ≠ 0 :=
  ne_of_eq_of_ne (total_checked seam1_0_9215) (by decide)

private theorem seam2_0_287 : subtotal (Upper.Check.periodTerm face fInt 2) 0 287 = 1 := by decide +kernel
private theorem seam2_287_288 : subtotal (Upper.Check.periodTerm face fInt 2) 287 288 = 0 := by decide +kernel
private theorem seam2_0_575 : subtotal (Upper.Check.periodTerm face fInt 2) 0 575 = 1 :=
  subtotal_join (lo := 0) (a := 287) (b := 288) seam2_0_287 seam2_287_288
private theorem seam2_575_288 : subtotal (Upper.Check.periodTerm face fInt 2) 575 288 = 0 := by decide +kernel
private theorem seam2_863_288 : subtotal (Upper.Check.periodTerm face fInt 2) 863 288 = 0 := by decide +kernel
private theorem seam2_575_576 : subtotal (Upper.Check.periodTerm face fInt 2) 575 576 = 0 :=
  subtotal_join (lo := 575) (a := 288) (b := 288) seam2_575_288 seam2_863_288
private theorem seam2_0_1151 : subtotal (Upper.Check.periodTerm face fInt 2) 0 1151 = 1 :=
  subtotal_join (lo := 0) (a := 575) (b := 576) seam2_0_575 seam2_575_576
private theorem seam2_1151_288 : subtotal (Upper.Check.periodTerm face fInt 2) 1151 288 = 0 := by decide +kernel
private theorem seam2_1439_288 : subtotal (Upper.Check.periodTerm face fInt 2) 1439 288 = 0 := by decide +kernel
private theorem seam2_1151_576 : subtotal (Upper.Check.periodTerm face fInt 2) 1151 576 = 0 :=
  subtotal_join (lo := 1151) (a := 288) (b := 288) seam2_1151_288 seam2_1439_288
private theorem seam2_1727_288 : subtotal (Upper.Check.periodTerm face fInt 2) 1727 288 = 0 := by decide +kernel
private theorem seam2_2015_288 : subtotal (Upper.Check.periodTerm face fInt 2) 2015 288 = 0 := by decide +kernel
private theorem seam2_1727_576 : subtotal (Upper.Check.periodTerm face fInt 2) 1727 576 = 0 :=
  subtotal_join (lo := 1727) (a := 288) (b := 288) seam2_1727_288 seam2_2015_288
private theorem seam2_1151_1152 : subtotal (Upper.Check.periodTerm face fInt 2) 1151 1152 = 0 :=
  subtotal_join (lo := 1151) (a := 576) (b := 576) seam2_1151_576 seam2_1727_576
private theorem seam2_0_2303 : subtotal (Upper.Check.periodTerm face fInt 2) 0 2303 = 1 :=
  subtotal_join (lo := 0) (a := 1151) (b := 1152) seam2_0_1151 seam2_1151_1152
private theorem seam2_2303_288 : subtotal (Upper.Check.periodTerm face fInt 2) 2303 288 = 0 := by decide +kernel
private theorem seam2_2591_288 : subtotal (Upper.Check.periodTerm face fInt 2) 2591 288 = 0 := by decide +kernel
private theorem seam2_2303_576 : subtotal (Upper.Check.periodTerm face fInt 2) 2303 576 = 0 :=
  subtotal_join (lo := 2303) (a := 288) (b := 288) seam2_2303_288 seam2_2591_288
private theorem seam2_2879_288 : subtotal (Upper.Check.periodTerm face fInt 2) 2879 288 = 0 := by decide +kernel
private theorem seam2_3167_288 : subtotal (Upper.Check.periodTerm face fInt 2) 3167 288 = 0 := by decide +kernel
private theorem seam2_2879_576 : subtotal (Upper.Check.periodTerm face fInt 2) 2879 576 = 0 :=
  subtotal_join (lo := 2879) (a := 288) (b := 288) seam2_2879_288 seam2_3167_288
private theorem seam2_2303_1152 : subtotal (Upper.Check.periodTerm face fInt 2) 2303 1152 = 0 :=
  subtotal_join (lo := 2303) (a := 576) (b := 576) seam2_2303_576 seam2_2879_576
private theorem seam2_3455_288 : subtotal (Upper.Check.periodTerm face fInt 2) 3455 288 = 0 := by decide +kernel
private theorem seam2_3743_288 : subtotal (Upper.Check.periodTerm face fInt 2) 3743 288 = 0 := by decide +kernel
private theorem seam2_3455_576 : subtotal (Upper.Check.periodTerm face fInt 2) 3455 576 = 0 :=
  subtotal_join (lo := 3455) (a := 288) (b := 288) seam2_3455_288 seam2_3743_288
private theorem seam2_4031_288 : subtotal (Upper.Check.periodTerm face fInt 2) 4031 288 = 0 := by decide +kernel
private theorem seam2_4319_288 : subtotal (Upper.Check.periodTerm face fInt 2) 4319 288 = 0 := by decide +kernel
private theorem seam2_4031_576 : subtotal (Upper.Check.periodTerm face fInt 2) 4031 576 = 0 :=
  subtotal_join (lo := 4031) (a := 288) (b := 288) seam2_4031_288 seam2_4319_288
private theorem seam2_3455_1152 : subtotal (Upper.Check.periodTerm face fInt 2) 3455 1152 = 0 :=
  subtotal_join (lo := 3455) (a := 576) (b := 576) seam2_3455_576 seam2_4031_576
private theorem seam2_2303_2304 : subtotal (Upper.Check.periodTerm face fInt 2) 2303 2304 = 0 :=
  subtotal_join (lo := 2303) (a := 1152) (b := 1152) seam2_2303_1152 seam2_3455_1152
private theorem seam2_0_4607 : subtotal (Upper.Check.periodTerm face fInt 2) 0 4607 = 1 :=
  subtotal_join (lo := 0) (a := 2303) (b := 2304) seam2_0_2303 seam2_2303_2304
private theorem seam2_4607_288 : subtotal (Upper.Check.periodTerm face fInt 2) 4607 288 = 0 := by decide +kernel
private theorem seam2_4895_288 : subtotal (Upper.Check.periodTerm face fInt 2) 4895 288 = 0 := by decide +kernel
private theorem seam2_4607_576 : subtotal (Upper.Check.periodTerm face fInt 2) 4607 576 = 0 :=
  subtotal_join (lo := 4607) (a := 288) (b := 288) seam2_4607_288 seam2_4895_288
private theorem seam2_5183_288 : subtotal (Upper.Check.periodTerm face fInt 2) 5183 288 = 0 := by decide +kernel
private theorem seam2_5471_288 : subtotal (Upper.Check.periodTerm face fInt 2) 5471 288 = 0 := by decide +kernel
private theorem seam2_5183_576 : subtotal (Upper.Check.periodTerm face fInt 2) 5183 576 = 0 :=
  subtotal_join (lo := 5183) (a := 288) (b := 288) seam2_5183_288 seam2_5471_288
private theorem seam2_4607_1152 : subtotal (Upper.Check.periodTerm face fInt 2) 4607 1152 = 0 :=
  subtotal_join (lo := 4607) (a := 576) (b := 576) seam2_4607_576 seam2_5183_576
private theorem seam2_5759_288 : subtotal (Upper.Check.periodTerm face fInt 2) 5759 288 = 0 := by decide +kernel
private theorem seam2_6047_288 : subtotal (Upper.Check.periodTerm face fInt 2) 6047 288 = 0 := by decide +kernel
private theorem seam2_5759_576 : subtotal (Upper.Check.periodTerm face fInt 2) 5759 576 = 0 :=
  subtotal_join (lo := 5759) (a := 288) (b := 288) seam2_5759_288 seam2_6047_288
private theorem seam2_6335_288 : subtotal (Upper.Check.periodTerm face fInt 2) 6335 288 = 0 := by decide +kernel
private theorem seam2_6623_288 : subtotal (Upper.Check.periodTerm face fInt 2) 6623 288 = 0 := by decide +kernel
private theorem seam2_6335_576 : subtotal (Upper.Check.periodTerm face fInt 2) 6335 576 = 0 :=
  subtotal_join (lo := 6335) (a := 288) (b := 288) seam2_6335_288 seam2_6623_288
private theorem seam2_5759_1152 : subtotal (Upper.Check.periodTerm face fInt 2) 5759 1152 = 0 :=
  subtotal_join (lo := 5759) (a := 576) (b := 576) seam2_5759_576 seam2_6335_576
private theorem seam2_4607_2304 : subtotal (Upper.Check.periodTerm face fInt 2) 4607 2304 = 0 :=
  subtotal_join (lo := 4607) (a := 1152) (b := 1152) seam2_4607_1152 seam2_5759_1152
private theorem seam2_6911_288 : subtotal (Upper.Check.periodTerm face fInt 2) 6911 288 = 0 := by decide +kernel
private theorem seam2_7199_288 : subtotal (Upper.Check.periodTerm face fInt 2) 7199 288 = 0 := by decide +kernel
private theorem seam2_6911_576 : subtotal (Upper.Check.periodTerm face fInt 2) 6911 576 = 0 :=
  subtotal_join (lo := 6911) (a := 288) (b := 288) seam2_6911_288 seam2_7199_288
private theorem seam2_7487_288 : subtotal (Upper.Check.periodTerm face fInt 2) 7487 288 = 0 := by decide +kernel
private theorem seam2_7775_288 : subtotal (Upper.Check.periodTerm face fInt 2) 7775 288 = 0 := by decide +kernel
private theorem seam2_7487_576 : subtotal (Upper.Check.periodTerm face fInt 2) 7487 576 = 0 :=
  subtotal_join (lo := 7487) (a := 288) (b := 288) seam2_7487_288 seam2_7775_288
private theorem seam2_6911_1152 : subtotal (Upper.Check.periodTerm face fInt 2) 6911 1152 = 0 :=
  subtotal_join (lo := 6911) (a := 576) (b := 576) seam2_6911_576 seam2_7487_576
private theorem seam2_8063_288 : subtotal (Upper.Check.periodTerm face fInt 2) 8063 288 = 0 := by decide +kernel
private theorem seam2_8351_288 : subtotal (Upper.Check.periodTerm face fInt 2) 8351 288 = 0 := by decide +kernel
private theorem seam2_8063_576 : subtotal (Upper.Check.periodTerm face fInt 2) 8063 576 = 0 :=
  subtotal_join (lo := 8063) (a := 288) (b := 288) seam2_8063_288 seam2_8351_288
private theorem seam2_8639_288 : subtotal (Upper.Check.periodTerm face fInt 2) 8639 288 = 0 := by decide +kernel
private theorem seam2_8927_288 : subtotal (Upper.Check.periodTerm face fInt 2) 8927 288 = 0 := by decide +kernel
private theorem seam2_8639_576 : subtotal (Upper.Check.periodTerm face fInt 2) 8639 576 = 0 :=
  subtotal_join (lo := 8639) (a := 288) (b := 288) seam2_8639_288 seam2_8927_288
private theorem seam2_8063_1152 : subtotal (Upper.Check.periodTerm face fInt 2) 8063 1152 = 0 :=
  subtotal_join (lo := 8063) (a := 576) (b := 576) seam2_8063_576 seam2_8639_576
private theorem seam2_6911_2304 : subtotal (Upper.Check.periodTerm face fInt 2) 6911 2304 = 0 :=
  subtotal_join (lo := 6911) (a := 1152) (b := 1152) seam2_6911_1152 seam2_8063_1152
private theorem seam2_4607_4608 : subtotal (Upper.Check.periodTerm face fInt 2) 4607 4608 = 0 :=
  subtotal_join (lo := 4607) (a := 2304) (b := 2304) seam2_4607_2304 seam2_6911_2304
private theorem seam2_0_9215 : subtotal (Upper.Check.periodTerm face fInt 2) 0 9215 = 1 :=
  subtotal_join (lo := 0) (a := 4607) (b := 4608) seam2_0_4607 seam2_4607_4608

theorem seam2 : (∑ u, (Upper.Check.periodTerm face fInt 2) u) ≠ 0 :=
  ne_of_eq_of_ne (total_checked seam2_0_9215) (by decide)

private theorem seam3_0_287 : subtotal (Upper.Check.periodTerm face fInt 3) 0 287 = -1 := by decide +kernel
private theorem seam3_287_288 : subtotal (Upper.Check.periodTerm face fInt 3) 287 288 = 0 := by decide +kernel
private theorem seam3_0_575 : subtotal (Upper.Check.periodTerm face fInt 3) 0 575 = -1 :=
  subtotal_join (lo := 0) (a := 287) (b := 288) seam3_0_287 seam3_287_288
private theorem seam3_575_288 : subtotal (Upper.Check.periodTerm face fInt 3) 575 288 = 0 := by decide +kernel
private theorem seam3_863_288 : subtotal (Upper.Check.periodTerm face fInt 3) 863 288 = 0 := by decide +kernel
private theorem seam3_575_576 : subtotal (Upper.Check.periodTerm face fInt 3) 575 576 = 0 :=
  subtotal_join (lo := 575) (a := 288) (b := 288) seam3_575_288 seam3_863_288
private theorem seam3_0_1151 : subtotal (Upper.Check.periodTerm face fInt 3) 0 1151 = -1 :=
  subtotal_join (lo := 0) (a := 575) (b := 576) seam3_0_575 seam3_575_576
private theorem seam3_1151_288 : subtotal (Upper.Check.periodTerm face fInt 3) 1151 288 = 0 := by decide +kernel
private theorem seam3_1439_288 : subtotal (Upper.Check.periodTerm face fInt 3) 1439 288 = 0 := by decide +kernel
private theorem seam3_1151_576 : subtotal (Upper.Check.periodTerm face fInt 3) 1151 576 = 0 :=
  subtotal_join (lo := 1151) (a := 288) (b := 288) seam3_1151_288 seam3_1439_288
private theorem seam3_1727_288 : subtotal (Upper.Check.periodTerm face fInt 3) 1727 288 = 0 := by decide +kernel
private theorem seam3_2015_288 : subtotal (Upper.Check.periodTerm face fInt 3) 2015 288 = 0 := by decide +kernel
private theorem seam3_1727_576 : subtotal (Upper.Check.periodTerm face fInt 3) 1727 576 = 0 :=
  subtotal_join (lo := 1727) (a := 288) (b := 288) seam3_1727_288 seam3_2015_288
private theorem seam3_1151_1152 : subtotal (Upper.Check.periodTerm face fInt 3) 1151 1152 = 0 :=
  subtotal_join (lo := 1151) (a := 576) (b := 576) seam3_1151_576 seam3_1727_576
private theorem seam3_0_2303 : subtotal (Upper.Check.periodTerm face fInt 3) 0 2303 = -1 :=
  subtotal_join (lo := 0) (a := 1151) (b := 1152) seam3_0_1151 seam3_1151_1152
private theorem seam3_2303_288 : subtotal (Upper.Check.periodTerm face fInt 3) 2303 288 = 0 := by decide +kernel
private theorem seam3_2591_288 : subtotal (Upper.Check.periodTerm face fInt 3) 2591 288 = 0 := by decide +kernel
private theorem seam3_2303_576 : subtotal (Upper.Check.periodTerm face fInt 3) 2303 576 = 0 :=
  subtotal_join (lo := 2303) (a := 288) (b := 288) seam3_2303_288 seam3_2591_288
private theorem seam3_2879_288 : subtotal (Upper.Check.periodTerm face fInt 3) 2879 288 = 0 := by decide +kernel
private theorem seam3_3167_288 : subtotal (Upper.Check.periodTerm face fInt 3) 3167 288 = 0 := by decide +kernel
private theorem seam3_2879_576 : subtotal (Upper.Check.periodTerm face fInt 3) 2879 576 = 0 :=
  subtotal_join (lo := 2879) (a := 288) (b := 288) seam3_2879_288 seam3_3167_288
private theorem seam3_2303_1152 : subtotal (Upper.Check.periodTerm face fInt 3) 2303 1152 = 0 :=
  subtotal_join (lo := 2303) (a := 576) (b := 576) seam3_2303_576 seam3_2879_576
private theorem seam3_3455_288 : subtotal (Upper.Check.periodTerm face fInt 3) 3455 288 = 0 := by decide +kernel
private theorem seam3_3743_288 : subtotal (Upper.Check.periodTerm face fInt 3) 3743 288 = 0 := by decide +kernel
private theorem seam3_3455_576 : subtotal (Upper.Check.periodTerm face fInt 3) 3455 576 = 0 :=
  subtotal_join (lo := 3455) (a := 288) (b := 288) seam3_3455_288 seam3_3743_288
private theorem seam3_4031_288 : subtotal (Upper.Check.periodTerm face fInt 3) 4031 288 = 0 := by decide +kernel
private theorem seam3_4319_288 : subtotal (Upper.Check.periodTerm face fInt 3) 4319 288 = 0 := by decide +kernel
private theorem seam3_4031_576 : subtotal (Upper.Check.periodTerm face fInt 3) 4031 576 = 0 :=
  subtotal_join (lo := 4031) (a := 288) (b := 288) seam3_4031_288 seam3_4319_288
private theorem seam3_3455_1152 : subtotal (Upper.Check.periodTerm face fInt 3) 3455 1152 = 0 :=
  subtotal_join (lo := 3455) (a := 576) (b := 576) seam3_3455_576 seam3_4031_576
private theorem seam3_2303_2304 : subtotal (Upper.Check.periodTerm face fInt 3) 2303 2304 = 0 :=
  subtotal_join (lo := 2303) (a := 1152) (b := 1152) seam3_2303_1152 seam3_3455_1152
private theorem seam3_0_4607 : subtotal (Upper.Check.periodTerm face fInt 3) 0 4607 = -1 :=
  subtotal_join (lo := 0) (a := 2303) (b := 2304) seam3_0_2303 seam3_2303_2304
private theorem seam3_4607_288 : subtotal (Upper.Check.periodTerm face fInt 3) 4607 288 = 0 := by decide +kernel
private theorem seam3_4895_288 : subtotal (Upper.Check.periodTerm face fInt 3) 4895 288 = 0 := by decide +kernel
private theorem seam3_4607_576 : subtotal (Upper.Check.periodTerm face fInt 3) 4607 576 = 0 :=
  subtotal_join (lo := 4607) (a := 288) (b := 288) seam3_4607_288 seam3_4895_288
private theorem seam3_5183_288 : subtotal (Upper.Check.periodTerm face fInt 3) 5183 288 = 0 := by decide +kernel
private theorem seam3_5471_288 : subtotal (Upper.Check.periodTerm face fInt 3) 5471 288 = 0 := by decide +kernel
private theorem seam3_5183_576 : subtotal (Upper.Check.periodTerm face fInt 3) 5183 576 = 0 :=
  subtotal_join (lo := 5183) (a := 288) (b := 288) seam3_5183_288 seam3_5471_288
private theorem seam3_4607_1152 : subtotal (Upper.Check.periodTerm face fInt 3) 4607 1152 = 0 :=
  subtotal_join (lo := 4607) (a := 576) (b := 576) seam3_4607_576 seam3_5183_576
private theorem seam3_5759_288 : subtotal (Upper.Check.periodTerm face fInt 3) 5759 288 = 0 := by decide +kernel
private theorem seam3_6047_288 : subtotal (Upper.Check.periodTerm face fInt 3) 6047 288 = 0 := by decide +kernel
private theorem seam3_5759_576 : subtotal (Upper.Check.periodTerm face fInt 3) 5759 576 = 0 :=
  subtotal_join (lo := 5759) (a := 288) (b := 288) seam3_5759_288 seam3_6047_288
private theorem seam3_6335_288 : subtotal (Upper.Check.periodTerm face fInt 3) 6335 288 = 0 := by decide +kernel
private theorem seam3_6623_288 : subtotal (Upper.Check.periodTerm face fInt 3) 6623 288 = 0 := by decide +kernel
private theorem seam3_6335_576 : subtotal (Upper.Check.periodTerm face fInt 3) 6335 576 = 0 :=
  subtotal_join (lo := 6335) (a := 288) (b := 288) seam3_6335_288 seam3_6623_288
private theorem seam3_5759_1152 : subtotal (Upper.Check.periodTerm face fInt 3) 5759 1152 = 0 :=
  subtotal_join (lo := 5759) (a := 576) (b := 576) seam3_5759_576 seam3_6335_576
private theorem seam3_4607_2304 : subtotal (Upper.Check.periodTerm face fInt 3) 4607 2304 = 0 :=
  subtotal_join (lo := 4607) (a := 1152) (b := 1152) seam3_4607_1152 seam3_5759_1152
private theorem seam3_6911_288 : subtotal (Upper.Check.periodTerm face fInt 3) 6911 288 = 0 := by decide +kernel
private theorem seam3_7199_288 : subtotal (Upper.Check.periodTerm face fInt 3) 7199 288 = 0 := by decide +kernel
private theorem seam3_6911_576 : subtotal (Upper.Check.periodTerm face fInt 3) 6911 576 = 0 :=
  subtotal_join (lo := 6911) (a := 288) (b := 288) seam3_6911_288 seam3_7199_288
private theorem seam3_7487_288 : subtotal (Upper.Check.periodTerm face fInt 3) 7487 288 = 0 := by decide +kernel
private theorem seam3_7775_288 : subtotal (Upper.Check.periodTerm face fInt 3) 7775 288 = 0 := by decide +kernel
private theorem seam3_7487_576 : subtotal (Upper.Check.periodTerm face fInt 3) 7487 576 = 0 :=
  subtotal_join (lo := 7487) (a := 288) (b := 288) seam3_7487_288 seam3_7775_288
private theorem seam3_6911_1152 : subtotal (Upper.Check.periodTerm face fInt 3) 6911 1152 = 0 :=
  subtotal_join (lo := 6911) (a := 576) (b := 576) seam3_6911_576 seam3_7487_576
private theorem seam3_8063_288 : subtotal (Upper.Check.periodTerm face fInt 3) 8063 288 = 0 := by decide +kernel
private theorem seam3_8351_288 : subtotal (Upper.Check.periodTerm face fInt 3) 8351 288 = 0 := by decide +kernel
private theorem seam3_8063_576 : subtotal (Upper.Check.periodTerm face fInt 3) 8063 576 = 0 :=
  subtotal_join (lo := 8063) (a := 288) (b := 288) seam3_8063_288 seam3_8351_288
private theorem seam3_8639_288 : subtotal (Upper.Check.periodTerm face fInt 3) 8639 288 = 0 := by decide +kernel
private theorem seam3_8927_288 : subtotal (Upper.Check.periodTerm face fInt 3) 8927 288 = 0 := by decide +kernel
private theorem seam3_8639_576 : subtotal (Upper.Check.periodTerm face fInt 3) 8639 576 = 0 :=
  subtotal_join (lo := 8639) (a := 288) (b := 288) seam3_8639_288 seam3_8927_288
private theorem seam3_8063_1152 : subtotal (Upper.Check.periodTerm face fInt 3) 8063 1152 = 0 :=
  subtotal_join (lo := 8063) (a := 576) (b := 576) seam3_8063_576 seam3_8639_576
private theorem seam3_6911_2304 : subtotal (Upper.Check.periodTerm face fInt 3) 6911 2304 = 0 :=
  subtotal_join (lo := 6911) (a := 1152) (b := 1152) seam3_6911_1152 seam3_8063_1152
private theorem seam3_4607_4608 : subtotal (Upper.Check.periodTerm face fInt 3) 4607 4608 = 0 :=
  subtotal_join (lo := 4607) (a := 2304) (b := 2304) seam3_4607_2304 seam3_6911_2304
private theorem seam3_0_9215 : subtotal (Upper.Check.periodTerm face fInt 3) 0 9215 = -1 :=
  subtotal_join (lo := 0) (a := 4607) (b := 4608) seam3_0_4607 seam3_4607_4608

theorem seam3 : (∑ u, (Upper.Check.periodTerm face fInt 3) u) ≠ 0 :=
  ne_of_eq_of_ne (total_checked seam3_0_9215) (by decide)

private theorem seam6_0_287 : subtotal (Upper.Check.periodTerm face fInt 6) 0 287 = -1 := by decide +kernel
private theorem seam6_287_288 : subtotal (Upper.Check.periodTerm face fInt 6) 287 288 = 0 := by decide +kernel
private theorem seam6_0_575 : subtotal (Upper.Check.periodTerm face fInt 6) 0 575 = -1 :=
  subtotal_join (lo := 0) (a := 287) (b := 288) seam6_0_287 seam6_287_288
private theorem seam6_575_288 : subtotal (Upper.Check.periodTerm face fInt 6) 575 288 = 0 := by decide +kernel
private theorem seam6_863_288 : subtotal (Upper.Check.periodTerm face fInt 6) 863 288 = 0 := by decide +kernel
private theorem seam6_575_576 : subtotal (Upper.Check.periodTerm face fInt 6) 575 576 = 0 :=
  subtotal_join (lo := 575) (a := 288) (b := 288) seam6_575_288 seam6_863_288
private theorem seam6_0_1151 : subtotal (Upper.Check.periodTerm face fInt 6) 0 1151 = -1 :=
  subtotal_join (lo := 0) (a := 575) (b := 576) seam6_0_575 seam6_575_576
private theorem seam6_1151_288 : subtotal (Upper.Check.periodTerm face fInt 6) 1151 288 = 0 := by decide +kernel
private theorem seam6_1439_288 : subtotal (Upper.Check.periodTerm face fInt 6) 1439 288 = 0 := by decide +kernel
private theorem seam6_1151_576 : subtotal (Upper.Check.periodTerm face fInt 6) 1151 576 = 0 :=
  subtotal_join (lo := 1151) (a := 288) (b := 288) seam6_1151_288 seam6_1439_288
private theorem seam6_1727_288 : subtotal (Upper.Check.periodTerm face fInt 6) 1727 288 = 0 := by decide +kernel
private theorem seam6_2015_288 : subtotal (Upper.Check.periodTerm face fInt 6) 2015 288 = 0 := by decide +kernel
private theorem seam6_1727_576 : subtotal (Upper.Check.periodTerm face fInt 6) 1727 576 = 0 :=
  subtotal_join (lo := 1727) (a := 288) (b := 288) seam6_1727_288 seam6_2015_288
private theorem seam6_1151_1152 : subtotal (Upper.Check.periodTerm face fInt 6) 1151 1152 = 0 :=
  subtotal_join (lo := 1151) (a := 576) (b := 576) seam6_1151_576 seam6_1727_576
private theorem seam6_0_2303 : subtotal (Upper.Check.periodTerm face fInt 6) 0 2303 = -1 :=
  subtotal_join (lo := 0) (a := 1151) (b := 1152) seam6_0_1151 seam6_1151_1152
private theorem seam6_2303_288 : subtotal (Upper.Check.periodTerm face fInt 6) 2303 288 = 0 := by decide +kernel
private theorem seam6_2591_288 : subtotal (Upper.Check.periodTerm face fInt 6) 2591 288 = 0 := by decide +kernel
private theorem seam6_2303_576 : subtotal (Upper.Check.periodTerm face fInt 6) 2303 576 = 0 :=
  subtotal_join (lo := 2303) (a := 288) (b := 288) seam6_2303_288 seam6_2591_288
private theorem seam6_2879_288 : subtotal (Upper.Check.periodTerm face fInt 6) 2879 288 = 0 := by decide +kernel
private theorem seam6_3167_288 : subtotal (Upper.Check.periodTerm face fInt 6) 3167 288 = 0 := by decide +kernel
private theorem seam6_2879_576 : subtotal (Upper.Check.periodTerm face fInt 6) 2879 576 = 0 :=
  subtotal_join (lo := 2879) (a := 288) (b := 288) seam6_2879_288 seam6_3167_288
private theorem seam6_2303_1152 : subtotal (Upper.Check.periodTerm face fInt 6) 2303 1152 = 0 :=
  subtotal_join (lo := 2303) (a := 576) (b := 576) seam6_2303_576 seam6_2879_576
private theorem seam6_3455_288 : subtotal (Upper.Check.periodTerm face fInt 6) 3455 288 = 0 := by decide +kernel
private theorem seam6_3743_288 : subtotal (Upper.Check.periodTerm face fInt 6) 3743 288 = 0 := by decide +kernel
private theorem seam6_3455_576 : subtotal (Upper.Check.periodTerm face fInt 6) 3455 576 = 0 :=
  subtotal_join (lo := 3455) (a := 288) (b := 288) seam6_3455_288 seam6_3743_288
private theorem seam6_4031_288 : subtotal (Upper.Check.periodTerm face fInt 6) 4031 288 = 0 := by decide +kernel
private theorem seam6_4319_288 : subtotal (Upper.Check.periodTerm face fInt 6) 4319 288 = 0 := by decide +kernel
private theorem seam6_4031_576 : subtotal (Upper.Check.periodTerm face fInt 6) 4031 576 = 0 :=
  subtotal_join (lo := 4031) (a := 288) (b := 288) seam6_4031_288 seam6_4319_288
private theorem seam6_3455_1152 : subtotal (Upper.Check.periodTerm face fInt 6) 3455 1152 = 0 :=
  subtotal_join (lo := 3455) (a := 576) (b := 576) seam6_3455_576 seam6_4031_576
private theorem seam6_2303_2304 : subtotal (Upper.Check.periodTerm face fInt 6) 2303 2304 = 0 :=
  subtotal_join (lo := 2303) (a := 1152) (b := 1152) seam6_2303_1152 seam6_3455_1152
private theorem seam6_0_4607 : subtotal (Upper.Check.periodTerm face fInt 6) 0 4607 = -1 :=
  subtotal_join (lo := 0) (a := 2303) (b := 2304) seam6_0_2303 seam6_2303_2304
private theorem seam6_4607_288 : subtotal (Upper.Check.periodTerm face fInt 6) 4607 288 = 0 := by decide +kernel
private theorem seam6_4895_288 : subtotal (Upper.Check.periodTerm face fInt 6) 4895 288 = 0 := by decide +kernel
private theorem seam6_4607_576 : subtotal (Upper.Check.periodTerm face fInt 6) 4607 576 = 0 :=
  subtotal_join (lo := 4607) (a := 288) (b := 288) seam6_4607_288 seam6_4895_288
private theorem seam6_5183_288 : subtotal (Upper.Check.periodTerm face fInt 6) 5183 288 = 0 := by decide +kernel
private theorem seam6_5471_288 : subtotal (Upper.Check.periodTerm face fInt 6) 5471 288 = 0 := by decide +kernel
private theorem seam6_5183_576 : subtotal (Upper.Check.periodTerm face fInt 6) 5183 576 = 0 :=
  subtotal_join (lo := 5183) (a := 288) (b := 288) seam6_5183_288 seam6_5471_288
private theorem seam6_4607_1152 : subtotal (Upper.Check.periodTerm face fInt 6) 4607 1152 = 0 :=
  subtotal_join (lo := 4607) (a := 576) (b := 576) seam6_4607_576 seam6_5183_576
private theorem seam6_5759_288 : subtotal (Upper.Check.periodTerm face fInt 6) 5759 288 = 0 := by decide +kernel
private theorem seam6_6047_288 : subtotal (Upper.Check.periodTerm face fInt 6) 6047 288 = 0 := by decide +kernel
private theorem seam6_5759_576 : subtotal (Upper.Check.periodTerm face fInt 6) 5759 576 = 0 :=
  subtotal_join (lo := 5759) (a := 288) (b := 288) seam6_5759_288 seam6_6047_288
private theorem seam6_6335_288 : subtotal (Upper.Check.periodTerm face fInt 6) 6335 288 = 0 := by decide +kernel
private theorem seam6_6623_288 : subtotal (Upper.Check.periodTerm face fInt 6) 6623 288 = 0 := by decide +kernel
private theorem seam6_6335_576 : subtotal (Upper.Check.periodTerm face fInt 6) 6335 576 = 0 :=
  subtotal_join (lo := 6335) (a := 288) (b := 288) seam6_6335_288 seam6_6623_288
private theorem seam6_5759_1152 : subtotal (Upper.Check.periodTerm face fInt 6) 5759 1152 = 0 :=
  subtotal_join (lo := 5759) (a := 576) (b := 576) seam6_5759_576 seam6_6335_576
private theorem seam6_4607_2304 : subtotal (Upper.Check.periodTerm face fInt 6) 4607 2304 = 0 :=
  subtotal_join (lo := 4607) (a := 1152) (b := 1152) seam6_4607_1152 seam6_5759_1152
private theorem seam6_6911_288 : subtotal (Upper.Check.periodTerm face fInt 6) 6911 288 = 0 := by decide +kernel
private theorem seam6_7199_288 : subtotal (Upper.Check.periodTerm face fInt 6) 7199 288 = 0 := by decide +kernel
private theorem seam6_6911_576 : subtotal (Upper.Check.periodTerm face fInt 6) 6911 576 = 0 :=
  subtotal_join (lo := 6911) (a := 288) (b := 288) seam6_6911_288 seam6_7199_288
private theorem seam6_7487_288 : subtotal (Upper.Check.periodTerm face fInt 6) 7487 288 = 0 := by decide +kernel
private theorem seam6_7775_288 : subtotal (Upper.Check.periodTerm face fInt 6) 7775 288 = 0 := by decide +kernel
private theorem seam6_7487_576 : subtotal (Upper.Check.periodTerm face fInt 6) 7487 576 = 0 :=
  subtotal_join (lo := 7487) (a := 288) (b := 288) seam6_7487_288 seam6_7775_288
private theorem seam6_6911_1152 : subtotal (Upper.Check.periodTerm face fInt 6) 6911 1152 = 0 :=
  subtotal_join (lo := 6911) (a := 576) (b := 576) seam6_6911_576 seam6_7487_576
private theorem seam6_8063_288 : subtotal (Upper.Check.periodTerm face fInt 6) 8063 288 = 0 := by decide +kernel
private theorem seam6_8351_288 : subtotal (Upper.Check.periodTerm face fInt 6) 8351 288 = 0 := by decide +kernel
private theorem seam6_8063_576 : subtotal (Upper.Check.periodTerm face fInt 6) 8063 576 = 0 :=
  subtotal_join (lo := 8063) (a := 288) (b := 288) seam6_8063_288 seam6_8351_288
private theorem seam6_8639_288 : subtotal (Upper.Check.periodTerm face fInt 6) 8639 288 = 0 := by decide +kernel
private theorem seam6_8927_288 : subtotal (Upper.Check.periodTerm face fInt 6) 8927 288 = 0 := by decide +kernel
private theorem seam6_8639_576 : subtotal (Upper.Check.periodTerm face fInt 6) 8639 576 = 0 :=
  subtotal_join (lo := 8639) (a := 288) (b := 288) seam6_8639_288 seam6_8927_288
private theorem seam6_8063_1152 : subtotal (Upper.Check.periodTerm face fInt 6) 8063 1152 = 0 :=
  subtotal_join (lo := 8063) (a := 576) (b := 576) seam6_8063_576 seam6_8639_576
private theorem seam6_6911_2304 : subtotal (Upper.Check.periodTerm face fInt 6) 6911 2304 = 0 :=
  subtotal_join (lo := 6911) (a := 1152) (b := 1152) seam6_6911_1152 seam6_8063_1152
private theorem seam6_4607_4608 : subtotal (Upper.Check.periodTerm face fInt 6) 4607 4608 = 0 :=
  subtotal_join (lo := 4607) (a := 2304) (b := 2304) seam6_4607_2304 seam6_6911_2304
private theorem seam6_0_9215 : subtotal (Upper.Check.periodTerm face fInt 6) 0 9215 = -1 :=
  subtotal_join (lo := 0) (a := 4607) (b := 4608) seam6_0_4607 seam6_4607_4608

theorem seam6 : (∑ u, (Upper.Check.periodTerm face fInt 6) u) ≠ 0 :=
  ne_of_eq_of_ne (total_checked seam6_0_9215) (by decide)

end TensorFrontiers.TR10.Cubic.Instance

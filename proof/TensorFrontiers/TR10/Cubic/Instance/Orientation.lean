module

public import TensorFrontiers.TR10.Cubic.Instance.Dual
public import TensorFrontiers.TR10.Cubic.Verify.Balance

/-! Coverage and opposite orientation of every triangular face. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


private theorem sorted_0_143 : block (distinct face) 0 143 = true := by decide +kernel
private theorem sorted_143_144 : block (distinct face) 143 144 = true := by decide +kernel
private theorem sorted_0_287 : block (distinct face) 0 287 = true :=
  block_join (lo := 0) (a := 143) (b := 144) sorted_0_143 sorted_143_144
private theorem sorted_287_144 : block (distinct face) 287 144 = true := by decide +kernel
private theorem sorted_431_144 : block (distinct face) 431 144 = true := by decide +kernel
private theorem sorted_287_288 : block (distinct face) 287 288 = true :=
  block_join (lo := 287) (a := 144) (b := 144) sorted_287_144 sorted_431_144
private theorem sorted_0_575 : block (distinct face) 0 575 = true :=
  block_join (lo := 0) (a := 287) (b := 288) sorted_0_287 sorted_287_288
private theorem sorted_575_144 : block (distinct face) 575 144 = true := by decide +kernel
private theorem sorted_719_144 : block (distinct face) 719 144 = true := by decide +kernel
private theorem sorted_575_288 : block (distinct face) 575 288 = true :=
  block_join (lo := 575) (a := 144) (b := 144) sorted_575_144 sorted_719_144
private theorem sorted_863_144 : block (distinct face) 863 144 = true := by decide +kernel
private theorem sorted_1007_144 : block (distinct face) 1007 144 = true := by decide +kernel
private theorem sorted_863_288 : block (distinct face) 863 288 = true :=
  block_join (lo := 863) (a := 144) (b := 144) sorted_863_144 sorted_1007_144
private theorem sorted_575_576 : block (distinct face) 575 576 = true :=
  block_join (lo := 575) (a := 288) (b := 288) sorted_575_288 sorted_863_288
private theorem sorted_0_1151 : block (distinct face) 0 1151 = true :=
  block_join (lo := 0) (a := 575) (b := 576) sorted_0_575 sorted_575_576
private theorem sorted_1151_144 : block (distinct face) 1151 144 = true := by decide +kernel
private theorem sorted_1295_144 : block (distinct face) 1295 144 = true := by decide +kernel
private theorem sorted_1151_288 : block (distinct face) 1151 288 = true :=
  block_join (lo := 1151) (a := 144) (b := 144) sorted_1151_144 sorted_1295_144
private theorem sorted_1439_144 : block (distinct face) 1439 144 = true := by decide +kernel
private theorem sorted_1583_144 : block (distinct face) 1583 144 = true := by decide +kernel
private theorem sorted_1439_288 : block (distinct face) 1439 288 = true :=
  block_join (lo := 1439) (a := 144) (b := 144) sorted_1439_144 sorted_1583_144
private theorem sorted_1151_576 : block (distinct face) 1151 576 = true :=
  block_join (lo := 1151) (a := 288) (b := 288) sorted_1151_288 sorted_1439_288
private theorem sorted_1727_144 : block (distinct face) 1727 144 = true := by decide +kernel
private theorem sorted_1871_144 : block (distinct face) 1871 144 = true := by decide +kernel
private theorem sorted_1727_288 : block (distinct face) 1727 288 = true :=
  block_join (lo := 1727) (a := 144) (b := 144) sorted_1727_144 sorted_1871_144
private theorem sorted_2015_144 : block (distinct face) 2015 144 = true := by decide +kernel
private theorem sorted_2159_144 : block (distinct face) 2159 144 = true := by decide +kernel
private theorem sorted_2015_288 : block (distinct face) 2015 288 = true :=
  block_join (lo := 2015) (a := 144) (b := 144) sorted_2015_144 sorted_2159_144
private theorem sorted_1727_576 : block (distinct face) 1727 576 = true :=
  block_join (lo := 1727) (a := 288) (b := 288) sorted_1727_288 sorted_2015_288
private theorem sorted_1151_1152 : block (distinct face) 1151 1152 = true :=
  block_join (lo := 1151) (a := 576) (b := 576) sorted_1151_576 sorted_1727_576
private theorem sorted_0_2303 : block (distinct face) 0 2303 = true :=
  block_join (lo := 0) (a := 1151) (b := 1152) sorted_0_1151 sorted_1151_1152
private theorem sorted_2303_144 : block (distinct face) 2303 144 = true := by decide +kernel
private theorem sorted_2447_144 : block (distinct face) 2447 144 = true := by decide +kernel
private theorem sorted_2303_288 : block (distinct face) 2303 288 = true :=
  block_join (lo := 2303) (a := 144) (b := 144) sorted_2303_144 sorted_2447_144
private theorem sorted_2591_144 : block (distinct face) 2591 144 = true := by decide +kernel
private theorem sorted_2735_144 : block (distinct face) 2735 144 = true := by decide +kernel
private theorem sorted_2591_288 : block (distinct face) 2591 288 = true :=
  block_join (lo := 2591) (a := 144) (b := 144) sorted_2591_144 sorted_2735_144
private theorem sorted_2303_576 : block (distinct face) 2303 576 = true :=
  block_join (lo := 2303) (a := 288) (b := 288) sorted_2303_288 sorted_2591_288
private theorem sorted_2879_144 : block (distinct face) 2879 144 = true := by decide +kernel
private theorem sorted_3023_144 : block (distinct face) 3023 144 = true := by decide +kernel
private theorem sorted_2879_288 : block (distinct face) 2879 288 = true :=
  block_join (lo := 2879) (a := 144) (b := 144) sorted_2879_144 sorted_3023_144
private theorem sorted_3167_144 : block (distinct face) 3167 144 = true := by decide +kernel
private theorem sorted_3311_144 : block (distinct face) 3311 144 = true := by decide +kernel
private theorem sorted_3167_288 : block (distinct face) 3167 288 = true :=
  block_join (lo := 3167) (a := 144) (b := 144) sorted_3167_144 sorted_3311_144
private theorem sorted_2879_576 : block (distinct face) 2879 576 = true :=
  block_join (lo := 2879) (a := 288) (b := 288) sorted_2879_288 sorted_3167_288
private theorem sorted_2303_1152 : block (distinct face) 2303 1152 = true :=
  block_join (lo := 2303) (a := 576) (b := 576) sorted_2303_576 sorted_2879_576
private theorem sorted_3455_144 : block (distinct face) 3455 144 = true := by decide +kernel
private theorem sorted_3599_144 : block (distinct face) 3599 144 = true := by decide +kernel
private theorem sorted_3455_288 : block (distinct face) 3455 288 = true :=
  block_join (lo := 3455) (a := 144) (b := 144) sorted_3455_144 sorted_3599_144
private theorem sorted_3743_144 : block (distinct face) 3743 144 = true := by decide +kernel
private theorem sorted_3887_144 : block (distinct face) 3887 144 = true := by decide +kernel
private theorem sorted_3743_288 : block (distinct face) 3743 288 = true :=
  block_join (lo := 3743) (a := 144) (b := 144) sorted_3743_144 sorted_3887_144
private theorem sorted_3455_576 : block (distinct face) 3455 576 = true :=
  block_join (lo := 3455) (a := 288) (b := 288) sorted_3455_288 sorted_3743_288
private theorem sorted_4031_144 : block (distinct face) 4031 144 = true := by decide +kernel
private theorem sorted_4175_144 : block (distinct face) 4175 144 = true := by decide +kernel
private theorem sorted_4031_288 : block (distinct face) 4031 288 = true :=
  block_join (lo := 4031) (a := 144) (b := 144) sorted_4031_144 sorted_4175_144
private theorem sorted_4319_144 : block (distinct face) 4319 144 = true := by decide +kernel
private theorem sorted_4463_144 : block (distinct face) 4463 144 = true := by decide +kernel
private theorem sorted_4319_288 : block (distinct face) 4319 288 = true :=
  block_join (lo := 4319) (a := 144) (b := 144) sorted_4319_144 sorted_4463_144
private theorem sorted_4031_576 : block (distinct face) 4031 576 = true :=
  block_join (lo := 4031) (a := 288) (b := 288) sorted_4031_288 sorted_4319_288
private theorem sorted_3455_1152 : block (distinct face) 3455 1152 = true :=
  block_join (lo := 3455) (a := 576) (b := 576) sorted_3455_576 sorted_4031_576
private theorem sorted_2303_2304 : block (distinct face) 2303 2304 = true :=
  block_join (lo := 2303) (a := 1152) (b := 1152) sorted_2303_1152 sorted_3455_1152
private theorem sorted_0_4607 : block (distinct face) 0 4607 = true :=
  block_join (lo := 0) (a := 2303) (b := 2304) sorted_0_2303 sorted_2303_2304
private theorem sorted_4607_144 : block (distinct face) 4607 144 = true := by decide +kernel
private theorem sorted_4751_144 : block (distinct face) 4751 144 = true := by decide +kernel
private theorem sorted_4607_288 : block (distinct face) 4607 288 = true :=
  block_join (lo := 4607) (a := 144) (b := 144) sorted_4607_144 sorted_4751_144
private theorem sorted_4895_144 : block (distinct face) 4895 144 = true := by decide +kernel
private theorem sorted_5039_144 : block (distinct face) 5039 144 = true := by decide +kernel
private theorem sorted_4895_288 : block (distinct face) 4895 288 = true :=
  block_join (lo := 4895) (a := 144) (b := 144) sorted_4895_144 sorted_5039_144
private theorem sorted_4607_576 : block (distinct face) 4607 576 = true :=
  block_join (lo := 4607) (a := 288) (b := 288) sorted_4607_288 sorted_4895_288
private theorem sorted_5183_144 : block (distinct face) 5183 144 = true := by decide +kernel
private theorem sorted_5327_144 : block (distinct face) 5327 144 = true := by decide +kernel
private theorem sorted_5183_288 : block (distinct face) 5183 288 = true :=
  block_join (lo := 5183) (a := 144) (b := 144) sorted_5183_144 sorted_5327_144
private theorem sorted_5471_144 : block (distinct face) 5471 144 = true := by decide +kernel
private theorem sorted_5615_144 : block (distinct face) 5615 144 = true := by decide +kernel
private theorem sorted_5471_288 : block (distinct face) 5471 288 = true :=
  block_join (lo := 5471) (a := 144) (b := 144) sorted_5471_144 sorted_5615_144
private theorem sorted_5183_576 : block (distinct face) 5183 576 = true :=
  block_join (lo := 5183) (a := 288) (b := 288) sorted_5183_288 sorted_5471_288
private theorem sorted_4607_1152 : block (distinct face) 4607 1152 = true :=
  block_join (lo := 4607) (a := 576) (b := 576) sorted_4607_576 sorted_5183_576
private theorem sorted_5759_144 : block (distinct face) 5759 144 = true := by decide +kernel
private theorem sorted_5903_144 : block (distinct face) 5903 144 = true := by decide +kernel
private theorem sorted_5759_288 : block (distinct face) 5759 288 = true :=
  block_join (lo := 5759) (a := 144) (b := 144) sorted_5759_144 sorted_5903_144
private theorem sorted_6047_144 : block (distinct face) 6047 144 = true := by decide +kernel
private theorem sorted_6191_144 : block (distinct face) 6191 144 = true := by decide +kernel
private theorem sorted_6047_288 : block (distinct face) 6047 288 = true :=
  block_join (lo := 6047) (a := 144) (b := 144) sorted_6047_144 sorted_6191_144
private theorem sorted_5759_576 : block (distinct face) 5759 576 = true :=
  block_join (lo := 5759) (a := 288) (b := 288) sorted_5759_288 sorted_6047_288
private theorem sorted_6335_144 : block (distinct face) 6335 144 = true := by decide +kernel
private theorem sorted_6479_144 : block (distinct face) 6479 144 = true := by decide +kernel
private theorem sorted_6335_288 : block (distinct face) 6335 288 = true :=
  block_join (lo := 6335) (a := 144) (b := 144) sorted_6335_144 sorted_6479_144
private theorem sorted_6623_144 : block (distinct face) 6623 144 = true := by decide +kernel
private theorem sorted_6767_144 : block (distinct face) 6767 144 = true := by decide +kernel
private theorem sorted_6623_288 : block (distinct face) 6623 288 = true :=
  block_join (lo := 6623) (a := 144) (b := 144) sorted_6623_144 sorted_6767_144
private theorem sorted_6335_576 : block (distinct face) 6335 576 = true :=
  block_join (lo := 6335) (a := 288) (b := 288) sorted_6335_288 sorted_6623_288
private theorem sorted_5759_1152 : block (distinct face) 5759 1152 = true :=
  block_join (lo := 5759) (a := 576) (b := 576) sorted_5759_576 sorted_6335_576
private theorem sorted_4607_2304 : block (distinct face) 4607 2304 = true :=
  block_join (lo := 4607) (a := 1152) (b := 1152) sorted_4607_1152 sorted_5759_1152
private theorem sorted_6911_144 : block (distinct face) 6911 144 = true := by decide +kernel
private theorem sorted_7055_144 : block (distinct face) 7055 144 = true := by decide +kernel
private theorem sorted_6911_288 : block (distinct face) 6911 288 = true :=
  block_join (lo := 6911) (a := 144) (b := 144) sorted_6911_144 sorted_7055_144
private theorem sorted_7199_144 : block (distinct face) 7199 144 = true := by decide +kernel
private theorem sorted_7343_144 : block (distinct face) 7343 144 = true := by decide +kernel
private theorem sorted_7199_288 : block (distinct face) 7199 288 = true :=
  block_join (lo := 7199) (a := 144) (b := 144) sorted_7199_144 sorted_7343_144
private theorem sorted_6911_576 : block (distinct face) 6911 576 = true :=
  block_join (lo := 6911) (a := 288) (b := 288) sorted_6911_288 sorted_7199_288
private theorem sorted_7487_144 : block (distinct face) 7487 144 = true := by decide +kernel
private theorem sorted_7631_144 : block (distinct face) 7631 144 = true := by decide +kernel
private theorem sorted_7487_288 : block (distinct face) 7487 288 = true :=
  block_join (lo := 7487) (a := 144) (b := 144) sorted_7487_144 sorted_7631_144
private theorem sorted_7775_144 : block (distinct face) 7775 144 = true := by decide +kernel
private theorem sorted_7919_144 : block (distinct face) 7919 144 = true := by decide +kernel
private theorem sorted_7775_288 : block (distinct face) 7775 288 = true :=
  block_join (lo := 7775) (a := 144) (b := 144) sorted_7775_144 sorted_7919_144
private theorem sorted_7487_576 : block (distinct face) 7487 576 = true :=
  block_join (lo := 7487) (a := 288) (b := 288) sorted_7487_288 sorted_7775_288
private theorem sorted_6911_1152 : block (distinct face) 6911 1152 = true :=
  block_join (lo := 6911) (a := 576) (b := 576) sorted_6911_576 sorted_7487_576
private theorem sorted_8063_144 : block (distinct face) 8063 144 = true := by decide +kernel
private theorem sorted_8207_144 : block (distinct face) 8207 144 = true := by decide +kernel
private theorem sorted_8063_288 : block (distinct face) 8063 288 = true :=
  block_join (lo := 8063) (a := 144) (b := 144) sorted_8063_144 sorted_8207_144
private theorem sorted_8351_144 : block (distinct face) 8351 144 = true := by decide +kernel
private theorem sorted_8495_144 : block (distinct face) 8495 144 = true := by decide +kernel
private theorem sorted_8351_288 : block (distinct face) 8351 288 = true :=
  block_join (lo := 8351) (a := 144) (b := 144) sorted_8351_144 sorted_8495_144
private theorem sorted_8063_576 : block (distinct face) 8063 576 = true :=
  block_join (lo := 8063) (a := 288) (b := 288) sorted_8063_288 sorted_8351_288
private theorem sorted_8639_144 : block (distinct face) 8639 144 = true := by decide +kernel
private theorem sorted_8783_144 : block (distinct face) 8783 144 = true := by decide +kernel
private theorem sorted_8639_288 : block (distinct face) 8639 288 = true :=
  block_join (lo := 8639) (a := 144) (b := 144) sorted_8639_144 sorted_8783_144
private theorem sorted_8927_144 : block (distinct face) 8927 144 = true := by decide +kernel
private theorem sorted_9071_144 : block (distinct face) 9071 144 = true := by decide +kernel
private theorem sorted_8927_288 : block (distinct face) 8927 288 = true :=
  block_join (lo := 8927) (a := 144) (b := 144) sorted_8927_144 sorted_9071_144
private theorem sorted_8639_576 : block (distinct face) 8639 576 = true :=
  block_join (lo := 8639) (a := 288) (b := 288) sorted_8639_288 sorted_8927_288
private theorem sorted_8063_1152 : block (distinct face) 8063 1152 = true :=
  block_join (lo := 8063) (a := 576) (b := 576) sorted_8063_576 sorted_8639_576
private theorem sorted_6911_2304 : block (distinct face) 6911 2304 = true :=
  block_join (lo := 6911) (a := 1152) (b := 1152) sorted_6911_1152 sorted_8063_1152
private theorem sorted_4607_4608 : block (distinct face) 4607 4608 = true :=
  block_join (lo := 4607) (a := 2304) (b := 2304) sorted_4607_2304 sorted_6911_2304
private theorem sorted_0_9215 : block (distinct face) 0 9215 = true :=
  block_join (lo := 0) (a := 4607) (b := 4608) sorted_0_4607 sorted_4607_4608

theorem sorted : ∀ u, (distinct face) u = true := all_checked sorted_0_9215

private theorem opposite_0_71 : block (paired face side) 0 71 = true := by decide +kernel
private theorem opposite_71_72 : block (paired face side) 71 72 = true := by decide +kernel
private theorem opposite_0_143 : block (paired face side) 0 143 = true :=
  block_join (lo := 0) (a := 71) (b := 72) opposite_0_71 opposite_71_72
private theorem opposite_143_72 : block (paired face side) 143 72 = true := by decide +kernel
private theorem opposite_215_72 : block (paired face side) 215 72 = true := by decide +kernel
private theorem opposite_143_144 : block (paired face side) 143 144 = true :=
  block_join (lo := 143) (a := 72) (b := 72) opposite_143_72 opposite_215_72
private theorem opposite_0_287 : block (paired face side) 0 287 = true :=
  block_join (lo := 0) (a := 143) (b := 144) opposite_0_143 opposite_143_144
private theorem opposite_287_72 : block (paired face side) 287 72 = true := by decide +kernel
private theorem opposite_359_72 : block (paired face side) 359 72 = true := by decide +kernel
private theorem opposite_287_144 : block (paired face side) 287 144 = true :=
  block_join (lo := 287) (a := 72) (b := 72) opposite_287_72 opposite_359_72
private theorem opposite_431_72 : block (paired face side) 431 72 = true := by decide +kernel
private theorem opposite_503_72 : block (paired face side) 503 72 = true := by decide +kernel
private theorem opposite_431_144 : block (paired face side) 431 144 = true :=
  block_join (lo := 431) (a := 72) (b := 72) opposite_431_72 opposite_503_72
private theorem opposite_287_288 : block (paired face side) 287 288 = true :=
  block_join (lo := 287) (a := 144) (b := 144) opposite_287_144 opposite_431_144
private theorem opposite_0_575 : block (paired face side) 0 575 = true :=
  block_join (lo := 0) (a := 287) (b := 288) opposite_0_287 opposite_287_288
private theorem opposite_575_72 : block (paired face side) 575 72 = true := by decide +kernel
private theorem opposite_647_72 : block (paired face side) 647 72 = true := by decide +kernel
private theorem opposite_575_144 : block (paired face side) 575 144 = true :=
  block_join (lo := 575) (a := 72) (b := 72) opposite_575_72 opposite_647_72
private theorem opposite_719_72 : block (paired face side) 719 72 = true := by decide +kernel
private theorem opposite_791_72 : block (paired face side) 791 72 = true := by decide +kernel
private theorem opposite_719_144 : block (paired face side) 719 144 = true :=
  block_join (lo := 719) (a := 72) (b := 72) opposite_719_72 opposite_791_72
private theorem opposite_575_288 : block (paired face side) 575 288 = true :=
  block_join (lo := 575) (a := 144) (b := 144) opposite_575_144 opposite_719_144
private theorem opposite_863_72 : block (paired face side) 863 72 = true := by decide +kernel
private theorem opposite_935_72 : block (paired face side) 935 72 = true := by decide +kernel
private theorem opposite_863_144 : block (paired face side) 863 144 = true :=
  block_join (lo := 863) (a := 72) (b := 72) opposite_863_72 opposite_935_72
private theorem opposite_1007_72 : block (paired face side) 1007 72 = true := by decide +kernel
private theorem opposite_1079_72 : block (paired face side) 1079 72 = true := by decide +kernel
private theorem opposite_1007_144 : block (paired face side) 1007 144 = true :=
  block_join (lo := 1007) (a := 72) (b := 72) opposite_1007_72 opposite_1079_72
private theorem opposite_863_288 : block (paired face side) 863 288 = true :=
  block_join (lo := 863) (a := 144) (b := 144) opposite_863_144 opposite_1007_144
private theorem opposite_575_576 : block (paired face side) 575 576 = true :=
  block_join (lo := 575) (a := 288) (b := 288) opposite_575_288 opposite_863_288
private theorem opposite_0_1151 : block (paired face side) 0 1151 = true :=
  block_join (lo := 0) (a := 575) (b := 576) opposite_0_575 opposite_575_576
private theorem opposite_1151_72 : block (paired face side) 1151 72 = true := by decide +kernel
private theorem opposite_1223_72 : block (paired face side) 1223 72 = true := by decide +kernel
private theorem opposite_1151_144 : block (paired face side) 1151 144 = true :=
  block_join (lo := 1151) (a := 72) (b := 72) opposite_1151_72 opposite_1223_72
private theorem opposite_1295_72 : block (paired face side) 1295 72 = true := by decide +kernel
private theorem opposite_1367_72 : block (paired face side) 1367 72 = true := by decide +kernel
private theorem opposite_1295_144 : block (paired face side) 1295 144 = true :=
  block_join (lo := 1295) (a := 72) (b := 72) opposite_1295_72 opposite_1367_72
private theorem opposite_1151_288 : block (paired face side) 1151 288 = true :=
  block_join (lo := 1151) (a := 144) (b := 144) opposite_1151_144 opposite_1295_144
private theorem opposite_1439_72 : block (paired face side) 1439 72 = true := by decide +kernel
private theorem opposite_1511_72 : block (paired face side) 1511 72 = true := by decide +kernel
private theorem opposite_1439_144 : block (paired face side) 1439 144 = true :=
  block_join (lo := 1439) (a := 72) (b := 72) opposite_1439_72 opposite_1511_72
private theorem opposite_1583_72 : block (paired face side) 1583 72 = true := by decide +kernel
private theorem opposite_1655_72 : block (paired face side) 1655 72 = true := by decide +kernel
private theorem opposite_1583_144 : block (paired face side) 1583 144 = true :=
  block_join (lo := 1583) (a := 72) (b := 72) opposite_1583_72 opposite_1655_72
private theorem opposite_1439_288 : block (paired face side) 1439 288 = true :=
  block_join (lo := 1439) (a := 144) (b := 144) opposite_1439_144 opposite_1583_144
private theorem opposite_1151_576 : block (paired face side) 1151 576 = true :=
  block_join (lo := 1151) (a := 288) (b := 288) opposite_1151_288 opposite_1439_288
private theorem opposite_1727_72 : block (paired face side) 1727 72 = true := by decide +kernel
private theorem opposite_1799_72 : block (paired face side) 1799 72 = true := by decide +kernel
private theorem opposite_1727_144 : block (paired face side) 1727 144 = true :=
  block_join (lo := 1727) (a := 72) (b := 72) opposite_1727_72 opposite_1799_72
private theorem opposite_1871_72 : block (paired face side) 1871 72 = true := by decide +kernel
private theorem opposite_1943_72 : block (paired face side) 1943 72 = true := by decide +kernel
private theorem opposite_1871_144 : block (paired face side) 1871 144 = true :=
  block_join (lo := 1871) (a := 72) (b := 72) opposite_1871_72 opposite_1943_72
private theorem opposite_1727_288 : block (paired face side) 1727 288 = true :=
  block_join (lo := 1727) (a := 144) (b := 144) opposite_1727_144 opposite_1871_144
private theorem opposite_2015_72 : block (paired face side) 2015 72 = true := by decide +kernel
private theorem opposite_2087_72 : block (paired face side) 2087 72 = true := by decide +kernel
private theorem opposite_2015_144 : block (paired face side) 2015 144 = true :=
  block_join (lo := 2015) (a := 72) (b := 72) opposite_2015_72 opposite_2087_72
private theorem opposite_2159_72 : block (paired face side) 2159 72 = true := by decide +kernel
private theorem opposite_2231_72 : block (paired face side) 2231 72 = true := by decide +kernel
private theorem opposite_2159_144 : block (paired face side) 2159 144 = true :=
  block_join (lo := 2159) (a := 72) (b := 72) opposite_2159_72 opposite_2231_72
private theorem opposite_2015_288 : block (paired face side) 2015 288 = true :=
  block_join (lo := 2015) (a := 144) (b := 144) opposite_2015_144 opposite_2159_144
private theorem opposite_1727_576 : block (paired face side) 1727 576 = true :=
  block_join (lo := 1727) (a := 288) (b := 288) opposite_1727_288 opposite_2015_288
private theorem opposite_1151_1152 : block (paired face side) 1151 1152 = true :=
  block_join (lo := 1151) (a := 576) (b := 576) opposite_1151_576 opposite_1727_576
private theorem opposite_0_2303 : block (paired face side) 0 2303 = true :=
  block_join (lo := 0) (a := 1151) (b := 1152) opposite_0_1151 opposite_1151_1152
private theorem opposite_2303_72 : block (paired face side) 2303 72 = true := by decide +kernel
private theorem opposite_2375_72 : block (paired face side) 2375 72 = true := by decide +kernel
private theorem opposite_2303_144 : block (paired face side) 2303 144 = true :=
  block_join (lo := 2303) (a := 72) (b := 72) opposite_2303_72 opposite_2375_72
private theorem opposite_2447_72 : block (paired face side) 2447 72 = true := by decide +kernel
private theorem opposite_2519_72 : block (paired face side) 2519 72 = true := by decide +kernel
private theorem opposite_2447_144 : block (paired face side) 2447 144 = true :=
  block_join (lo := 2447) (a := 72) (b := 72) opposite_2447_72 opposite_2519_72
private theorem opposite_2303_288 : block (paired face side) 2303 288 = true :=
  block_join (lo := 2303) (a := 144) (b := 144) opposite_2303_144 opposite_2447_144
private theorem opposite_2591_72 : block (paired face side) 2591 72 = true := by decide +kernel
private theorem opposite_2663_72 : block (paired face side) 2663 72 = true := by decide +kernel
private theorem opposite_2591_144 : block (paired face side) 2591 144 = true :=
  block_join (lo := 2591) (a := 72) (b := 72) opposite_2591_72 opposite_2663_72
private theorem opposite_2735_72 : block (paired face side) 2735 72 = true := by decide +kernel
private theorem opposite_2807_72 : block (paired face side) 2807 72 = true := by decide +kernel
private theorem opposite_2735_144 : block (paired face side) 2735 144 = true :=
  block_join (lo := 2735) (a := 72) (b := 72) opposite_2735_72 opposite_2807_72
private theorem opposite_2591_288 : block (paired face side) 2591 288 = true :=
  block_join (lo := 2591) (a := 144) (b := 144) opposite_2591_144 opposite_2735_144
private theorem opposite_2303_576 : block (paired face side) 2303 576 = true :=
  block_join (lo := 2303) (a := 288) (b := 288) opposite_2303_288 opposite_2591_288
private theorem opposite_2879_72 : block (paired face side) 2879 72 = true := by decide +kernel
private theorem opposite_2951_72 : block (paired face side) 2951 72 = true := by decide +kernel
private theorem opposite_2879_144 : block (paired face side) 2879 144 = true :=
  block_join (lo := 2879) (a := 72) (b := 72) opposite_2879_72 opposite_2951_72
private theorem opposite_3023_72 : block (paired face side) 3023 72 = true := by decide +kernel
private theorem opposite_3095_72 : block (paired face side) 3095 72 = true := by decide +kernel
private theorem opposite_3023_144 : block (paired face side) 3023 144 = true :=
  block_join (lo := 3023) (a := 72) (b := 72) opposite_3023_72 opposite_3095_72
private theorem opposite_2879_288 : block (paired face side) 2879 288 = true :=
  block_join (lo := 2879) (a := 144) (b := 144) opposite_2879_144 opposite_3023_144
private theorem opposite_3167_72 : block (paired face side) 3167 72 = true := by decide +kernel
private theorem opposite_3239_72 : block (paired face side) 3239 72 = true := by decide +kernel
private theorem opposite_3167_144 : block (paired face side) 3167 144 = true :=
  block_join (lo := 3167) (a := 72) (b := 72) opposite_3167_72 opposite_3239_72
private theorem opposite_3311_72 : block (paired face side) 3311 72 = true := by decide +kernel
private theorem opposite_3383_72 : block (paired face side) 3383 72 = true := by decide +kernel
private theorem opposite_3311_144 : block (paired face side) 3311 144 = true :=
  block_join (lo := 3311) (a := 72) (b := 72) opposite_3311_72 opposite_3383_72
private theorem opposite_3167_288 : block (paired face side) 3167 288 = true :=
  block_join (lo := 3167) (a := 144) (b := 144) opposite_3167_144 opposite_3311_144
private theorem opposite_2879_576 : block (paired face side) 2879 576 = true :=
  block_join (lo := 2879) (a := 288) (b := 288) opposite_2879_288 opposite_3167_288
private theorem opposite_2303_1152 : block (paired face side) 2303 1152 = true :=
  block_join (lo := 2303) (a := 576) (b := 576) opposite_2303_576 opposite_2879_576
private theorem opposite_3455_72 : block (paired face side) 3455 72 = true := by decide +kernel
private theorem opposite_3527_72 : block (paired face side) 3527 72 = true := by decide +kernel
private theorem opposite_3455_144 : block (paired face side) 3455 144 = true :=
  block_join (lo := 3455) (a := 72) (b := 72) opposite_3455_72 opposite_3527_72
private theorem opposite_3599_72 : block (paired face side) 3599 72 = true := by decide +kernel
private theorem opposite_3671_72 : block (paired face side) 3671 72 = true := by decide +kernel
private theorem opposite_3599_144 : block (paired face side) 3599 144 = true :=
  block_join (lo := 3599) (a := 72) (b := 72) opposite_3599_72 opposite_3671_72
private theorem opposite_3455_288 : block (paired face side) 3455 288 = true :=
  block_join (lo := 3455) (a := 144) (b := 144) opposite_3455_144 opposite_3599_144
private theorem opposite_3743_72 : block (paired face side) 3743 72 = true := by decide +kernel
private theorem opposite_3815_72 : block (paired face side) 3815 72 = true := by decide +kernel
private theorem opposite_3743_144 : block (paired face side) 3743 144 = true :=
  block_join (lo := 3743) (a := 72) (b := 72) opposite_3743_72 opposite_3815_72
private theorem opposite_3887_72 : block (paired face side) 3887 72 = true := by decide +kernel
private theorem opposite_3959_72 : block (paired face side) 3959 72 = true := by decide +kernel
private theorem opposite_3887_144 : block (paired face side) 3887 144 = true :=
  block_join (lo := 3887) (a := 72) (b := 72) opposite_3887_72 opposite_3959_72
private theorem opposite_3743_288 : block (paired face side) 3743 288 = true :=
  block_join (lo := 3743) (a := 144) (b := 144) opposite_3743_144 opposite_3887_144
private theorem opposite_3455_576 : block (paired face side) 3455 576 = true :=
  block_join (lo := 3455) (a := 288) (b := 288) opposite_3455_288 opposite_3743_288
private theorem opposite_4031_72 : block (paired face side) 4031 72 = true := by decide +kernel
private theorem opposite_4103_72 : block (paired face side) 4103 72 = true := by decide +kernel
private theorem opposite_4031_144 : block (paired face side) 4031 144 = true :=
  block_join (lo := 4031) (a := 72) (b := 72) opposite_4031_72 opposite_4103_72
private theorem opposite_4175_72 : block (paired face side) 4175 72 = true := by decide +kernel
private theorem opposite_4247_72 : block (paired face side) 4247 72 = true := by decide +kernel
private theorem opposite_4175_144 : block (paired face side) 4175 144 = true :=
  block_join (lo := 4175) (a := 72) (b := 72) opposite_4175_72 opposite_4247_72
private theorem opposite_4031_288 : block (paired face side) 4031 288 = true :=
  block_join (lo := 4031) (a := 144) (b := 144) opposite_4031_144 opposite_4175_144
private theorem opposite_4319_72 : block (paired face side) 4319 72 = true := by decide +kernel
private theorem opposite_4391_72 : block (paired face side) 4391 72 = true := by decide +kernel
private theorem opposite_4319_144 : block (paired face side) 4319 144 = true :=
  block_join (lo := 4319) (a := 72) (b := 72) opposite_4319_72 opposite_4391_72
private theorem opposite_4463_72 : block (paired face side) 4463 72 = true := by decide +kernel
private theorem opposite_4535_72 : block (paired face side) 4535 72 = true := by decide +kernel
private theorem opposite_4463_144 : block (paired face side) 4463 144 = true :=
  block_join (lo := 4463) (a := 72) (b := 72) opposite_4463_72 opposite_4535_72
private theorem opposite_4319_288 : block (paired face side) 4319 288 = true :=
  block_join (lo := 4319) (a := 144) (b := 144) opposite_4319_144 opposite_4463_144
private theorem opposite_4031_576 : block (paired face side) 4031 576 = true :=
  block_join (lo := 4031) (a := 288) (b := 288) opposite_4031_288 opposite_4319_288
private theorem opposite_3455_1152 : block (paired face side) 3455 1152 = true :=
  block_join (lo := 3455) (a := 576) (b := 576) opposite_3455_576 opposite_4031_576
private theorem opposite_2303_2304 : block (paired face side) 2303 2304 = true :=
  block_join (lo := 2303) (a := 1152) (b := 1152) opposite_2303_1152 opposite_3455_1152
private theorem opposite_0_4607 : block (paired face side) 0 4607 = true :=
  block_join (lo := 0) (a := 2303) (b := 2304) opposite_0_2303 opposite_2303_2304
private theorem opposite_4607_72 : block (paired face side) 4607 72 = true := by decide +kernel
private theorem opposite_4679_72 : block (paired face side) 4679 72 = true := by decide +kernel
private theorem opposite_4607_144 : block (paired face side) 4607 144 = true :=
  block_join (lo := 4607) (a := 72) (b := 72) opposite_4607_72 opposite_4679_72
private theorem opposite_4751_72 : block (paired face side) 4751 72 = true := by decide +kernel
private theorem opposite_4823_72 : block (paired face side) 4823 72 = true := by decide +kernel
private theorem opposite_4751_144 : block (paired face side) 4751 144 = true :=
  block_join (lo := 4751) (a := 72) (b := 72) opposite_4751_72 opposite_4823_72
private theorem opposite_4607_288 : block (paired face side) 4607 288 = true :=
  block_join (lo := 4607) (a := 144) (b := 144) opposite_4607_144 opposite_4751_144
private theorem opposite_4895_72 : block (paired face side) 4895 72 = true := by decide +kernel
private theorem opposite_4967_72 : block (paired face side) 4967 72 = true := by decide +kernel
private theorem opposite_4895_144 : block (paired face side) 4895 144 = true :=
  block_join (lo := 4895) (a := 72) (b := 72) opposite_4895_72 opposite_4967_72
private theorem opposite_5039_72 : block (paired face side) 5039 72 = true := by decide +kernel
private theorem opposite_5111_72 : block (paired face side) 5111 72 = true := by decide +kernel
private theorem opposite_5039_144 : block (paired face side) 5039 144 = true :=
  block_join (lo := 5039) (a := 72) (b := 72) opposite_5039_72 opposite_5111_72
private theorem opposite_4895_288 : block (paired face side) 4895 288 = true :=
  block_join (lo := 4895) (a := 144) (b := 144) opposite_4895_144 opposite_5039_144
private theorem opposite_4607_576 : block (paired face side) 4607 576 = true :=
  block_join (lo := 4607) (a := 288) (b := 288) opposite_4607_288 opposite_4895_288
private theorem opposite_5183_72 : block (paired face side) 5183 72 = true := by decide +kernel
private theorem opposite_5255_72 : block (paired face side) 5255 72 = true := by decide +kernel
private theorem opposite_5183_144 : block (paired face side) 5183 144 = true :=
  block_join (lo := 5183) (a := 72) (b := 72) opposite_5183_72 opposite_5255_72
private theorem opposite_5327_72 : block (paired face side) 5327 72 = true := by decide +kernel
private theorem opposite_5399_72 : block (paired face side) 5399 72 = true := by decide +kernel
private theorem opposite_5327_144 : block (paired face side) 5327 144 = true :=
  block_join (lo := 5327) (a := 72) (b := 72) opposite_5327_72 opposite_5399_72
private theorem opposite_5183_288 : block (paired face side) 5183 288 = true :=
  block_join (lo := 5183) (a := 144) (b := 144) opposite_5183_144 opposite_5327_144
private theorem opposite_5471_72 : block (paired face side) 5471 72 = true := by decide +kernel
private theorem opposite_5543_72 : block (paired face side) 5543 72 = true := by decide +kernel
private theorem opposite_5471_144 : block (paired face side) 5471 144 = true :=
  block_join (lo := 5471) (a := 72) (b := 72) opposite_5471_72 opposite_5543_72
private theorem opposite_5615_72 : block (paired face side) 5615 72 = true := by decide +kernel
private theorem opposite_5687_72 : block (paired face side) 5687 72 = true := by decide +kernel
private theorem opposite_5615_144 : block (paired face side) 5615 144 = true :=
  block_join (lo := 5615) (a := 72) (b := 72) opposite_5615_72 opposite_5687_72
private theorem opposite_5471_288 : block (paired face side) 5471 288 = true :=
  block_join (lo := 5471) (a := 144) (b := 144) opposite_5471_144 opposite_5615_144
private theorem opposite_5183_576 : block (paired face side) 5183 576 = true :=
  block_join (lo := 5183) (a := 288) (b := 288) opposite_5183_288 opposite_5471_288
private theorem opposite_4607_1152 : block (paired face side) 4607 1152 = true :=
  block_join (lo := 4607) (a := 576) (b := 576) opposite_4607_576 opposite_5183_576
private theorem opposite_5759_72 : block (paired face side) 5759 72 = true := by decide +kernel
private theorem opposite_5831_72 : block (paired face side) 5831 72 = true := by decide +kernel
private theorem opposite_5759_144 : block (paired face side) 5759 144 = true :=
  block_join (lo := 5759) (a := 72) (b := 72) opposite_5759_72 opposite_5831_72
private theorem opposite_5903_72 : block (paired face side) 5903 72 = true := by decide +kernel
private theorem opposite_5975_72 : block (paired face side) 5975 72 = true := by decide +kernel
private theorem opposite_5903_144 : block (paired face side) 5903 144 = true :=
  block_join (lo := 5903) (a := 72) (b := 72) opposite_5903_72 opposite_5975_72
private theorem opposite_5759_288 : block (paired face side) 5759 288 = true :=
  block_join (lo := 5759) (a := 144) (b := 144) opposite_5759_144 opposite_5903_144
private theorem opposite_6047_72 : block (paired face side) 6047 72 = true := by decide +kernel
private theorem opposite_6119_72 : block (paired face side) 6119 72 = true := by decide +kernel
private theorem opposite_6047_144 : block (paired face side) 6047 144 = true :=
  block_join (lo := 6047) (a := 72) (b := 72) opposite_6047_72 opposite_6119_72
private theorem opposite_6191_72 : block (paired face side) 6191 72 = true := by decide +kernel
private theorem opposite_6263_72 : block (paired face side) 6263 72 = true := by decide +kernel
private theorem opposite_6191_144 : block (paired face side) 6191 144 = true :=
  block_join (lo := 6191) (a := 72) (b := 72) opposite_6191_72 opposite_6263_72
private theorem opposite_6047_288 : block (paired face side) 6047 288 = true :=
  block_join (lo := 6047) (a := 144) (b := 144) opposite_6047_144 opposite_6191_144
private theorem opposite_5759_576 : block (paired face side) 5759 576 = true :=
  block_join (lo := 5759) (a := 288) (b := 288) opposite_5759_288 opposite_6047_288
private theorem opposite_6335_72 : block (paired face side) 6335 72 = true := by decide +kernel
private theorem opposite_6407_72 : block (paired face side) 6407 72 = true := by decide +kernel
private theorem opposite_6335_144 : block (paired face side) 6335 144 = true :=
  block_join (lo := 6335) (a := 72) (b := 72) opposite_6335_72 opposite_6407_72
private theorem opposite_6479_72 : block (paired face side) 6479 72 = true := by decide +kernel
private theorem opposite_6551_72 : block (paired face side) 6551 72 = true := by decide +kernel
private theorem opposite_6479_144 : block (paired face side) 6479 144 = true :=
  block_join (lo := 6479) (a := 72) (b := 72) opposite_6479_72 opposite_6551_72
private theorem opposite_6335_288 : block (paired face side) 6335 288 = true :=
  block_join (lo := 6335) (a := 144) (b := 144) opposite_6335_144 opposite_6479_144
private theorem opposite_6623_72 : block (paired face side) 6623 72 = true := by decide +kernel
private theorem opposite_6695_72 : block (paired face side) 6695 72 = true := by decide +kernel
private theorem opposite_6623_144 : block (paired face side) 6623 144 = true :=
  block_join (lo := 6623) (a := 72) (b := 72) opposite_6623_72 opposite_6695_72
private theorem opposite_6767_72 : block (paired face side) 6767 72 = true := by decide +kernel
private theorem opposite_6839_72 : block (paired face side) 6839 72 = true := by decide +kernel
private theorem opposite_6767_144 : block (paired face side) 6767 144 = true :=
  block_join (lo := 6767) (a := 72) (b := 72) opposite_6767_72 opposite_6839_72
private theorem opposite_6623_288 : block (paired face side) 6623 288 = true :=
  block_join (lo := 6623) (a := 144) (b := 144) opposite_6623_144 opposite_6767_144
private theorem opposite_6335_576 : block (paired face side) 6335 576 = true :=
  block_join (lo := 6335) (a := 288) (b := 288) opposite_6335_288 opposite_6623_288
private theorem opposite_5759_1152 : block (paired face side) 5759 1152 = true :=
  block_join (lo := 5759) (a := 576) (b := 576) opposite_5759_576 opposite_6335_576
private theorem opposite_4607_2304 : block (paired face side) 4607 2304 = true :=
  block_join (lo := 4607) (a := 1152) (b := 1152) opposite_4607_1152 opposite_5759_1152
private theorem opposite_6911_72 : block (paired face side) 6911 72 = true := by decide +kernel
private theorem opposite_6983_72 : block (paired face side) 6983 72 = true := by decide +kernel
private theorem opposite_6911_144 : block (paired face side) 6911 144 = true :=
  block_join (lo := 6911) (a := 72) (b := 72) opposite_6911_72 opposite_6983_72
private theorem opposite_7055_72 : block (paired face side) 7055 72 = true := by decide +kernel
private theorem opposite_7127_72 : block (paired face side) 7127 72 = true := by decide +kernel
private theorem opposite_7055_144 : block (paired face side) 7055 144 = true :=
  block_join (lo := 7055) (a := 72) (b := 72) opposite_7055_72 opposite_7127_72
private theorem opposite_6911_288 : block (paired face side) 6911 288 = true :=
  block_join (lo := 6911) (a := 144) (b := 144) opposite_6911_144 opposite_7055_144
private theorem opposite_7199_72 : block (paired face side) 7199 72 = true := by decide +kernel
private theorem opposite_7271_72 : block (paired face side) 7271 72 = true := by decide +kernel
private theorem opposite_7199_144 : block (paired face side) 7199 144 = true :=
  block_join (lo := 7199) (a := 72) (b := 72) opposite_7199_72 opposite_7271_72
private theorem opposite_7343_72 : block (paired face side) 7343 72 = true := by decide +kernel
private theorem opposite_7415_72 : block (paired face side) 7415 72 = true := by decide +kernel
private theorem opposite_7343_144 : block (paired face side) 7343 144 = true :=
  block_join (lo := 7343) (a := 72) (b := 72) opposite_7343_72 opposite_7415_72
private theorem opposite_7199_288 : block (paired face side) 7199 288 = true :=
  block_join (lo := 7199) (a := 144) (b := 144) opposite_7199_144 opposite_7343_144
private theorem opposite_6911_576 : block (paired face side) 6911 576 = true :=
  block_join (lo := 6911) (a := 288) (b := 288) opposite_6911_288 opposite_7199_288
private theorem opposite_7487_72 : block (paired face side) 7487 72 = true := by decide +kernel
private theorem opposite_7559_72 : block (paired face side) 7559 72 = true := by decide +kernel
private theorem opposite_7487_144 : block (paired face side) 7487 144 = true :=
  block_join (lo := 7487) (a := 72) (b := 72) opposite_7487_72 opposite_7559_72
private theorem opposite_7631_72 : block (paired face side) 7631 72 = true := by decide +kernel
private theorem opposite_7703_72 : block (paired face side) 7703 72 = true := by decide +kernel
private theorem opposite_7631_144 : block (paired face side) 7631 144 = true :=
  block_join (lo := 7631) (a := 72) (b := 72) opposite_7631_72 opposite_7703_72
private theorem opposite_7487_288 : block (paired face side) 7487 288 = true :=
  block_join (lo := 7487) (a := 144) (b := 144) opposite_7487_144 opposite_7631_144
private theorem opposite_7775_72 : block (paired face side) 7775 72 = true := by decide +kernel
private theorem opposite_7847_72 : block (paired face side) 7847 72 = true := by decide +kernel
private theorem opposite_7775_144 : block (paired face side) 7775 144 = true :=
  block_join (lo := 7775) (a := 72) (b := 72) opposite_7775_72 opposite_7847_72
private theorem opposite_7919_72 : block (paired face side) 7919 72 = true := by decide +kernel
private theorem opposite_7991_72 : block (paired face side) 7991 72 = true := by decide +kernel
private theorem opposite_7919_144 : block (paired face side) 7919 144 = true :=
  block_join (lo := 7919) (a := 72) (b := 72) opposite_7919_72 opposite_7991_72
private theorem opposite_7775_288 : block (paired face side) 7775 288 = true :=
  block_join (lo := 7775) (a := 144) (b := 144) opposite_7775_144 opposite_7919_144
private theorem opposite_7487_576 : block (paired face side) 7487 576 = true :=
  block_join (lo := 7487) (a := 288) (b := 288) opposite_7487_288 opposite_7775_288
private theorem opposite_6911_1152 : block (paired face side) 6911 1152 = true :=
  block_join (lo := 6911) (a := 576) (b := 576) opposite_6911_576 opposite_7487_576
private theorem opposite_8063_72 : block (paired face side) 8063 72 = true := by decide +kernel
private theorem opposite_8135_72 : block (paired face side) 8135 72 = true := by decide +kernel
private theorem opposite_8063_144 : block (paired face side) 8063 144 = true :=
  block_join (lo := 8063) (a := 72) (b := 72) opposite_8063_72 opposite_8135_72
private theorem opposite_8207_72 : block (paired face side) 8207 72 = true := by decide +kernel
private theorem opposite_8279_72 : block (paired face side) 8279 72 = true := by decide +kernel
private theorem opposite_8207_144 : block (paired face side) 8207 144 = true :=
  block_join (lo := 8207) (a := 72) (b := 72) opposite_8207_72 opposite_8279_72
private theorem opposite_8063_288 : block (paired face side) 8063 288 = true :=
  block_join (lo := 8063) (a := 144) (b := 144) opposite_8063_144 opposite_8207_144
private theorem opposite_8351_72 : block (paired face side) 8351 72 = true := by decide +kernel
private theorem opposite_8423_72 : block (paired face side) 8423 72 = true := by decide +kernel
private theorem opposite_8351_144 : block (paired face side) 8351 144 = true :=
  block_join (lo := 8351) (a := 72) (b := 72) opposite_8351_72 opposite_8423_72
private theorem opposite_8495_72 : block (paired face side) 8495 72 = true := by decide +kernel
private theorem opposite_8567_72 : block (paired face side) 8567 72 = true := by decide +kernel
private theorem opposite_8495_144 : block (paired face side) 8495 144 = true :=
  block_join (lo := 8495) (a := 72) (b := 72) opposite_8495_72 opposite_8567_72
private theorem opposite_8351_288 : block (paired face side) 8351 288 = true :=
  block_join (lo := 8351) (a := 144) (b := 144) opposite_8351_144 opposite_8495_144
private theorem opposite_8063_576 : block (paired face side) 8063 576 = true :=
  block_join (lo := 8063) (a := 288) (b := 288) opposite_8063_288 opposite_8351_288
private theorem opposite_8639_72 : block (paired face side) 8639 72 = true := by decide +kernel
private theorem opposite_8711_72 : block (paired face side) 8711 72 = true := by decide +kernel
private theorem opposite_8639_144 : block (paired face side) 8639 144 = true :=
  block_join (lo := 8639) (a := 72) (b := 72) opposite_8639_72 opposite_8711_72
private theorem opposite_8783_72 : block (paired face side) 8783 72 = true := by decide +kernel
private theorem opposite_8855_72 : block (paired face side) 8855 72 = true := by decide +kernel
private theorem opposite_8783_144 : block (paired face side) 8783 144 = true :=
  block_join (lo := 8783) (a := 72) (b := 72) opposite_8783_72 opposite_8855_72
private theorem opposite_8639_288 : block (paired face side) 8639 288 = true :=
  block_join (lo := 8639) (a := 144) (b := 144) opposite_8639_144 opposite_8783_144
private theorem opposite_8927_72 : block (paired face side) 8927 72 = true := by decide +kernel
private theorem opposite_8999_72 : block (paired face side) 8999 72 = true := by decide +kernel
private theorem opposite_8927_144 : block (paired face side) 8927 144 = true :=
  block_join (lo := 8927) (a := 72) (b := 72) opposite_8927_72 opposite_8999_72
private theorem opposite_9071_72 : block (paired face side) 9071 72 = true := by decide +kernel
private theorem opposite_9143_72 : block (paired face side) 9143 72 = true := by decide +kernel
private theorem opposite_9071_144 : block (paired face side) 9071 144 = true :=
  block_join (lo := 9071) (a := 72) (b := 72) opposite_9071_72 opposite_9143_72
private theorem opposite_8927_288 : block (paired face side) 8927 288 = true :=
  block_join (lo := 8927) (a := 144) (b := 144) opposite_8927_144 opposite_9071_144
private theorem opposite_8639_576 : block (paired face side) 8639 576 = true :=
  block_join (lo := 8639) (a := 288) (b := 288) opposite_8639_288 opposite_8927_288
private theorem opposite_8063_1152 : block (paired face side) 8063 1152 = true :=
  block_join (lo := 8063) (a := 576) (b := 576) opposite_8063_576 opposite_8639_576
private theorem opposite_6911_2304 : block (paired face side) 6911 2304 = true :=
  block_join (lo := 6911) (a := 1152) (b := 1152) opposite_6911_1152 opposite_8063_1152
private theorem opposite_4607_4608 : block (paired face side) 4607 4608 = true :=
  block_join (lo := 4607) (a := 2304) (b := 2304) opposite_4607_2304 opposite_6911_2304
private theorem opposite_0_9215 : block (paired face side) 0 9215 = true :=
  block_join (lo := 0) (a := 4607) (b := 4608) opposite_0_4607 opposite_4607_4608
private theorem opposite_9215_71 : block (paired face side) 9215 71 = true := by decide +kernel
private theorem opposite_9286_72 : block (paired face side) 9286 72 = true := by decide +kernel
private theorem opposite_9215_143 : block (paired face side) 9215 143 = true :=
  block_join (lo := 9215) (a := 71) (b := 72) opposite_9215_71 opposite_9286_72
private theorem opposite_9358_72 : block (paired face side) 9358 72 = true := by decide +kernel
private theorem opposite_9430_72 : block (paired face side) 9430 72 = true := by decide +kernel
private theorem opposite_9358_144 : block (paired face side) 9358 144 = true :=
  block_join (lo := 9358) (a := 72) (b := 72) opposite_9358_72 opposite_9430_72
private theorem opposite_9215_287 : block (paired face side) 9215 287 = true :=
  block_join (lo := 9215) (a := 143) (b := 144) opposite_9215_143 opposite_9358_144
private theorem opposite_9502_72 : block (paired face side) 9502 72 = true := by decide +kernel
private theorem opposite_9574_72 : block (paired face side) 9574 72 = true := by decide +kernel
private theorem opposite_9502_144 : block (paired face side) 9502 144 = true :=
  block_join (lo := 9502) (a := 72) (b := 72) opposite_9502_72 opposite_9574_72
private theorem opposite_9646_72 : block (paired face side) 9646 72 = true := by decide +kernel
private theorem opposite_9718_72 : block (paired face side) 9718 72 = true := by decide +kernel
private theorem opposite_9646_144 : block (paired face side) 9646 144 = true :=
  block_join (lo := 9646) (a := 72) (b := 72) opposite_9646_72 opposite_9718_72
private theorem opposite_9502_288 : block (paired face side) 9502 288 = true :=
  block_join (lo := 9502) (a := 144) (b := 144) opposite_9502_144 opposite_9646_144
private theorem opposite_9215_575 : block (paired face side) 9215 575 = true :=
  block_join (lo := 9215) (a := 287) (b := 288) opposite_9215_287 opposite_9502_288
private theorem opposite_9790_72 : block (paired face side) 9790 72 = true := by decide +kernel
private theorem opposite_9862_72 : block (paired face side) 9862 72 = true := by decide +kernel
private theorem opposite_9790_144 : block (paired face side) 9790 144 = true :=
  block_join (lo := 9790) (a := 72) (b := 72) opposite_9790_72 opposite_9862_72
private theorem opposite_9934_72 : block (paired face side) 9934 72 = true := by decide +kernel
private theorem opposite_10006_72 : block (paired face side) 10006 72 = true := by decide +kernel
private theorem opposite_9934_144 : block (paired face side) 9934 144 = true :=
  block_join (lo := 9934) (a := 72) (b := 72) opposite_9934_72 opposite_10006_72
private theorem opposite_9790_288 : block (paired face side) 9790 288 = true :=
  block_join (lo := 9790) (a := 144) (b := 144) opposite_9790_144 opposite_9934_144
private theorem opposite_10078_72 : block (paired face side) 10078 72 = true := by decide +kernel
private theorem opposite_10150_72 : block (paired face side) 10150 72 = true := by decide +kernel
private theorem opposite_10078_144 : block (paired face side) 10078 144 = true :=
  block_join (lo := 10078) (a := 72) (b := 72) opposite_10078_72 opposite_10150_72
private theorem opposite_10222_72 : block (paired face side) 10222 72 = true := by decide +kernel
private theorem opposite_10294_72 : block (paired face side) 10294 72 = true := by decide +kernel
private theorem opposite_10222_144 : block (paired face side) 10222 144 = true :=
  block_join (lo := 10222) (a := 72) (b := 72) opposite_10222_72 opposite_10294_72
private theorem opposite_10078_288 : block (paired face side) 10078 288 = true :=
  block_join (lo := 10078) (a := 144) (b := 144) opposite_10078_144 opposite_10222_144
private theorem opposite_9790_576 : block (paired face side) 9790 576 = true :=
  block_join (lo := 9790) (a := 288) (b := 288) opposite_9790_288 opposite_10078_288
private theorem opposite_9215_1151 : block (paired face side) 9215 1151 = true :=
  block_join (lo := 9215) (a := 575) (b := 576) opposite_9215_575 opposite_9790_576
private theorem opposite_10366_72 : block (paired face side) 10366 72 = true := by decide +kernel
private theorem opposite_10438_72 : block (paired face side) 10438 72 = true := by decide +kernel
private theorem opposite_10366_144 : block (paired face side) 10366 144 = true :=
  block_join (lo := 10366) (a := 72) (b := 72) opposite_10366_72 opposite_10438_72
private theorem opposite_10510_72 : block (paired face side) 10510 72 = true := by decide +kernel
private theorem opposite_10582_72 : block (paired face side) 10582 72 = true := by decide +kernel
private theorem opposite_10510_144 : block (paired face side) 10510 144 = true :=
  block_join (lo := 10510) (a := 72) (b := 72) opposite_10510_72 opposite_10582_72
private theorem opposite_10366_288 : block (paired face side) 10366 288 = true :=
  block_join (lo := 10366) (a := 144) (b := 144) opposite_10366_144 opposite_10510_144
private theorem opposite_10654_72 : block (paired face side) 10654 72 = true := by decide +kernel
private theorem opposite_10726_72 : block (paired face side) 10726 72 = true := by decide +kernel
private theorem opposite_10654_144 : block (paired face side) 10654 144 = true :=
  block_join (lo := 10654) (a := 72) (b := 72) opposite_10654_72 opposite_10726_72
private theorem opposite_10798_72 : block (paired face side) 10798 72 = true := by decide +kernel
private theorem opposite_10870_72 : block (paired face side) 10870 72 = true := by decide +kernel
private theorem opposite_10798_144 : block (paired face side) 10798 144 = true :=
  block_join (lo := 10798) (a := 72) (b := 72) opposite_10798_72 opposite_10870_72
private theorem opposite_10654_288 : block (paired face side) 10654 288 = true :=
  block_join (lo := 10654) (a := 144) (b := 144) opposite_10654_144 opposite_10798_144
private theorem opposite_10366_576 : block (paired face side) 10366 576 = true :=
  block_join (lo := 10366) (a := 288) (b := 288) opposite_10366_288 opposite_10654_288
private theorem opposite_10942_72 : block (paired face side) 10942 72 = true := by decide +kernel
private theorem opposite_11014_72 : block (paired face side) 11014 72 = true := by decide +kernel
private theorem opposite_10942_144 : block (paired face side) 10942 144 = true :=
  block_join (lo := 10942) (a := 72) (b := 72) opposite_10942_72 opposite_11014_72
private theorem opposite_11086_72 : block (paired face side) 11086 72 = true := by decide +kernel
private theorem opposite_11158_72 : block (paired face side) 11158 72 = true := by decide +kernel
private theorem opposite_11086_144 : block (paired face side) 11086 144 = true :=
  block_join (lo := 11086) (a := 72) (b := 72) opposite_11086_72 opposite_11158_72
private theorem opposite_10942_288 : block (paired face side) 10942 288 = true :=
  block_join (lo := 10942) (a := 144) (b := 144) opposite_10942_144 opposite_11086_144
private theorem opposite_11230_72 : block (paired face side) 11230 72 = true := by decide +kernel
private theorem opposite_11302_72 : block (paired face side) 11302 72 = true := by decide +kernel
private theorem opposite_11230_144 : block (paired face side) 11230 144 = true :=
  block_join (lo := 11230) (a := 72) (b := 72) opposite_11230_72 opposite_11302_72
private theorem opposite_11374_72 : block (paired face side) 11374 72 = true := by decide +kernel
private theorem opposite_11446_72 : block (paired face side) 11446 72 = true := by decide +kernel
private theorem opposite_11374_144 : block (paired face side) 11374 144 = true :=
  block_join (lo := 11374) (a := 72) (b := 72) opposite_11374_72 opposite_11446_72
private theorem opposite_11230_288 : block (paired face side) 11230 288 = true :=
  block_join (lo := 11230) (a := 144) (b := 144) opposite_11230_144 opposite_11374_144
private theorem opposite_10942_576 : block (paired face side) 10942 576 = true :=
  block_join (lo := 10942) (a := 288) (b := 288) opposite_10942_288 opposite_11230_288
private theorem opposite_10366_1152 : block (paired face side) 10366 1152 = true :=
  block_join (lo := 10366) (a := 576) (b := 576) opposite_10366_576 opposite_10942_576
private theorem opposite_9215_2303 : block (paired face side) 9215 2303 = true :=
  block_join (lo := 9215) (a := 1151) (b := 1152) opposite_9215_1151 opposite_10366_1152
private theorem opposite_11518_72 : block (paired face side) 11518 72 = true := by decide +kernel
private theorem opposite_11590_72 : block (paired face side) 11590 72 = true := by decide +kernel
private theorem opposite_11518_144 : block (paired face side) 11518 144 = true :=
  block_join (lo := 11518) (a := 72) (b := 72) opposite_11518_72 opposite_11590_72
private theorem opposite_11662_72 : block (paired face side) 11662 72 = true := by decide +kernel
private theorem opposite_11734_72 : block (paired face side) 11734 72 = true := by decide +kernel
private theorem opposite_11662_144 : block (paired face side) 11662 144 = true :=
  block_join (lo := 11662) (a := 72) (b := 72) opposite_11662_72 opposite_11734_72
private theorem opposite_11518_288 : block (paired face side) 11518 288 = true :=
  block_join (lo := 11518) (a := 144) (b := 144) opposite_11518_144 opposite_11662_144
private theorem opposite_11806_72 : block (paired face side) 11806 72 = true := by decide +kernel
private theorem opposite_11878_72 : block (paired face side) 11878 72 = true := by decide +kernel
private theorem opposite_11806_144 : block (paired face side) 11806 144 = true :=
  block_join (lo := 11806) (a := 72) (b := 72) opposite_11806_72 opposite_11878_72
private theorem opposite_11950_72 : block (paired face side) 11950 72 = true := by decide +kernel
private theorem opposite_12022_72 : block (paired face side) 12022 72 = true := by decide +kernel
private theorem opposite_11950_144 : block (paired face side) 11950 144 = true :=
  block_join (lo := 11950) (a := 72) (b := 72) opposite_11950_72 opposite_12022_72
private theorem opposite_11806_288 : block (paired face side) 11806 288 = true :=
  block_join (lo := 11806) (a := 144) (b := 144) opposite_11806_144 opposite_11950_144
private theorem opposite_11518_576 : block (paired face side) 11518 576 = true :=
  block_join (lo := 11518) (a := 288) (b := 288) opposite_11518_288 opposite_11806_288
private theorem opposite_12094_72 : block (paired face side) 12094 72 = true := by decide +kernel
private theorem opposite_12166_72 : block (paired face side) 12166 72 = true := by decide +kernel
private theorem opposite_12094_144 : block (paired face side) 12094 144 = true :=
  block_join (lo := 12094) (a := 72) (b := 72) opposite_12094_72 opposite_12166_72
private theorem opposite_12238_72 : block (paired face side) 12238 72 = true := by decide +kernel
private theorem opposite_12310_72 : block (paired face side) 12310 72 = true := by decide +kernel
private theorem opposite_12238_144 : block (paired face side) 12238 144 = true :=
  block_join (lo := 12238) (a := 72) (b := 72) opposite_12238_72 opposite_12310_72
private theorem opposite_12094_288 : block (paired face side) 12094 288 = true :=
  block_join (lo := 12094) (a := 144) (b := 144) opposite_12094_144 opposite_12238_144
private theorem opposite_12382_72 : block (paired face side) 12382 72 = true := by decide +kernel
private theorem opposite_12454_72 : block (paired face side) 12454 72 = true := by decide +kernel
private theorem opposite_12382_144 : block (paired face side) 12382 144 = true :=
  block_join (lo := 12382) (a := 72) (b := 72) opposite_12382_72 opposite_12454_72
private theorem opposite_12526_72 : block (paired face side) 12526 72 = true := by decide +kernel
private theorem opposite_12598_72 : block (paired face side) 12598 72 = true := by decide +kernel
private theorem opposite_12526_144 : block (paired face side) 12526 144 = true :=
  block_join (lo := 12526) (a := 72) (b := 72) opposite_12526_72 opposite_12598_72
private theorem opposite_12382_288 : block (paired face side) 12382 288 = true :=
  block_join (lo := 12382) (a := 144) (b := 144) opposite_12382_144 opposite_12526_144
private theorem opposite_12094_576 : block (paired face side) 12094 576 = true :=
  block_join (lo := 12094) (a := 288) (b := 288) opposite_12094_288 opposite_12382_288
private theorem opposite_11518_1152 : block (paired face side) 11518 1152 = true :=
  block_join (lo := 11518) (a := 576) (b := 576) opposite_11518_576 opposite_12094_576
private theorem opposite_12670_72 : block (paired face side) 12670 72 = true := by decide +kernel
private theorem opposite_12742_72 : block (paired face side) 12742 72 = true := by decide +kernel
private theorem opposite_12670_144 : block (paired face side) 12670 144 = true :=
  block_join (lo := 12670) (a := 72) (b := 72) opposite_12670_72 opposite_12742_72
private theorem opposite_12814_72 : block (paired face side) 12814 72 = true := by decide +kernel
private theorem opposite_12886_72 : block (paired face side) 12886 72 = true := by decide +kernel
private theorem opposite_12814_144 : block (paired face side) 12814 144 = true :=
  block_join (lo := 12814) (a := 72) (b := 72) opposite_12814_72 opposite_12886_72
private theorem opposite_12670_288 : block (paired face side) 12670 288 = true :=
  block_join (lo := 12670) (a := 144) (b := 144) opposite_12670_144 opposite_12814_144
private theorem opposite_12958_72 : block (paired face side) 12958 72 = true := by decide +kernel
private theorem opposite_13030_72 : block (paired face side) 13030 72 = true := by decide +kernel
private theorem opposite_12958_144 : block (paired face side) 12958 144 = true :=
  block_join (lo := 12958) (a := 72) (b := 72) opposite_12958_72 opposite_13030_72
private theorem opposite_13102_72 : block (paired face side) 13102 72 = true := by decide +kernel
private theorem opposite_13174_72 : block (paired face side) 13174 72 = true := by decide +kernel
private theorem opposite_13102_144 : block (paired face side) 13102 144 = true :=
  block_join (lo := 13102) (a := 72) (b := 72) opposite_13102_72 opposite_13174_72
private theorem opposite_12958_288 : block (paired face side) 12958 288 = true :=
  block_join (lo := 12958) (a := 144) (b := 144) opposite_12958_144 opposite_13102_144
private theorem opposite_12670_576 : block (paired face side) 12670 576 = true :=
  block_join (lo := 12670) (a := 288) (b := 288) opposite_12670_288 opposite_12958_288
private theorem opposite_13246_72 : block (paired face side) 13246 72 = true := by decide +kernel
private theorem opposite_13318_72 : block (paired face side) 13318 72 = true := by decide +kernel
private theorem opposite_13246_144 : block (paired face side) 13246 144 = true :=
  block_join (lo := 13246) (a := 72) (b := 72) opposite_13246_72 opposite_13318_72
private theorem opposite_13390_72 : block (paired face side) 13390 72 = true := by decide +kernel
private theorem opposite_13462_72 : block (paired face side) 13462 72 = true := by decide +kernel
private theorem opposite_13390_144 : block (paired face side) 13390 144 = true :=
  block_join (lo := 13390) (a := 72) (b := 72) opposite_13390_72 opposite_13462_72
private theorem opposite_13246_288 : block (paired face side) 13246 288 = true :=
  block_join (lo := 13246) (a := 144) (b := 144) opposite_13246_144 opposite_13390_144
private theorem opposite_13534_72 : block (paired face side) 13534 72 = true := by decide +kernel
private theorem opposite_13606_72 : block (paired face side) 13606 72 = true := by decide +kernel
private theorem opposite_13534_144 : block (paired face side) 13534 144 = true :=
  block_join (lo := 13534) (a := 72) (b := 72) opposite_13534_72 opposite_13606_72
private theorem opposite_13678_72 : block (paired face side) 13678 72 = true := by decide +kernel
private theorem opposite_13750_72 : block (paired face side) 13750 72 = true := by decide +kernel
private theorem opposite_13678_144 : block (paired face side) 13678 144 = true :=
  block_join (lo := 13678) (a := 72) (b := 72) opposite_13678_72 opposite_13750_72
private theorem opposite_13534_288 : block (paired face side) 13534 288 = true :=
  block_join (lo := 13534) (a := 144) (b := 144) opposite_13534_144 opposite_13678_144
private theorem opposite_13246_576 : block (paired face side) 13246 576 = true :=
  block_join (lo := 13246) (a := 288) (b := 288) opposite_13246_288 opposite_13534_288
private theorem opposite_12670_1152 : block (paired face side) 12670 1152 = true :=
  block_join (lo := 12670) (a := 576) (b := 576) opposite_12670_576 opposite_13246_576
private theorem opposite_11518_2304 : block (paired face side) 11518 2304 = true :=
  block_join (lo := 11518) (a := 1152) (b := 1152) opposite_11518_1152 opposite_12670_1152
private theorem opposite_9215_4607 : block (paired face side) 9215 4607 = true :=
  block_join (lo := 9215) (a := 2303) (b := 2304) opposite_9215_2303 opposite_11518_2304
private theorem opposite_13822_72 : block (paired face side) 13822 72 = true := by decide +kernel
private theorem opposite_13894_72 : block (paired face side) 13894 72 = true := by decide +kernel
private theorem opposite_13822_144 : block (paired face side) 13822 144 = true :=
  block_join (lo := 13822) (a := 72) (b := 72) opposite_13822_72 opposite_13894_72
private theorem opposite_13966_72 : block (paired face side) 13966 72 = true := by decide +kernel
private theorem opposite_14038_72 : block (paired face side) 14038 72 = true := by decide +kernel
private theorem opposite_13966_144 : block (paired face side) 13966 144 = true :=
  block_join (lo := 13966) (a := 72) (b := 72) opposite_13966_72 opposite_14038_72
private theorem opposite_13822_288 : block (paired face side) 13822 288 = true :=
  block_join (lo := 13822) (a := 144) (b := 144) opposite_13822_144 opposite_13966_144
private theorem opposite_14110_72 : block (paired face side) 14110 72 = true := by decide +kernel
private theorem opposite_14182_72 : block (paired face side) 14182 72 = true := by decide +kernel
private theorem opposite_14110_144 : block (paired face side) 14110 144 = true :=
  block_join (lo := 14110) (a := 72) (b := 72) opposite_14110_72 opposite_14182_72
private theorem opposite_14254_72 : block (paired face side) 14254 72 = true := by decide +kernel
private theorem opposite_14326_72 : block (paired face side) 14326 72 = true := by decide +kernel
private theorem opposite_14254_144 : block (paired face side) 14254 144 = true :=
  block_join (lo := 14254) (a := 72) (b := 72) opposite_14254_72 opposite_14326_72
private theorem opposite_14110_288 : block (paired face side) 14110 288 = true :=
  block_join (lo := 14110) (a := 144) (b := 144) opposite_14110_144 opposite_14254_144
private theorem opposite_13822_576 : block (paired face side) 13822 576 = true :=
  block_join (lo := 13822) (a := 288) (b := 288) opposite_13822_288 opposite_14110_288
private theorem opposite_14398_72 : block (paired face side) 14398 72 = true := by decide +kernel
private theorem opposite_14470_72 : block (paired face side) 14470 72 = true := by decide +kernel
private theorem opposite_14398_144 : block (paired face side) 14398 144 = true :=
  block_join (lo := 14398) (a := 72) (b := 72) opposite_14398_72 opposite_14470_72
private theorem opposite_14542_72 : block (paired face side) 14542 72 = true := by decide +kernel
private theorem opposite_14614_72 : block (paired face side) 14614 72 = true := by decide +kernel
private theorem opposite_14542_144 : block (paired face side) 14542 144 = true :=
  block_join (lo := 14542) (a := 72) (b := 72) opposite_14542_72 opposite_14614_72
private theorem opposite_14398_288 : block (paired face side) 14398 288 = true :=
  block_join (lo := 14398) (a := 144) (b := 144) opposite_14398_144 opposite_14542_144
private theorem opposite_14686_72 : block (paired face side) 14686 72 = true := by decide +kernel
private theorem opposite_14758_72 : block (paired face side) 14758 72 = true := by decide +kernel
private theorem opposite_14686_144 : block (paired face side) 14686 144 = true :=
  block_join (lo := 14686) (a := 72) (b := 72) opposite_14686_72 opposite_14758_72
private theorem opposite_14830_72 : block (paired face side) 14830 72 = true := by decide +kernel
private theorem opposite_14902_72 : block (paired face side) 14902 72 = true := by decide +kernel
private theorem opposite_14830_144 : block (paired face side) 14830 144 = true :=
  block_join (lo := 14830) (a := 72) (b := 72) opposite_14830_72 opposite_14902_72
private theorem opposite_14686_288 : block (paired face side) 14686 288 = true :=
  block_join (lo := 14686) (a := 144) (b := 144) opposite_14686_144 opposite_14830_144
private theorem opposite_14398_576 : block (paired face side) 14398 576 = true :=
  block_join (lo := 14398) (a := 288) (b := 288) opposite_14398_288 opposite_14686_288
private theorem opposite_13822_1152 : block (paired face side) 13822 1152 = true :=
  block_join (lo := 13822) (a := 576) (b := 576) opposite_13822_576 opposite_14398_576
private theorem opposite_14974_72 : block (paired face side) 14974 72 = true := by decide +kernel
private theorem opposite_15046_72 : block (paired face side) 15046 72 = true := by decide +kernel
private theorem opposite_14974_144 : block (paired face side) 14974 144 = true :=
  block_join (lo := 14974) (a := 72) (b := 72) opposite_14974_72 opposite_15046_72
private theorem opposite_15118_72 : block (paired face side) 15118 72 = true := by decide +kernel
private theorem opposite_15190_72 : block (paired face side) 15190 72 = true := by decide +kernel
private theorem opposite_15118_144 : block (paired face side) 15118 144 = true :=
  block_join (lo := 15118) (a := 72) (b := 72) opposite_15118_72 opposite_15190_72
private theorem opposite_14974_288 : block (paired face side) 14974 288 = true :=
  block_join (lo := 14974) (a := 144) (b := 144) opposite_14974_144 opposite_15118_144
private theorem opposite_15262_72 : block (paired face side) 15262 72 = true := by decide +kernel
private theorem opposite_15334_72 : block (paired face side) 15334 72 = true := by decide +kernel
private theorem opposite_15262_144 : block (paired face side) 15262 144 = true :=
  block_join (lo := 15262) (a := 72) (b := 72) opposite_15262_72 opposite_15334_72
private theorem opposite_15406_72 : block (paired face side) 15406 72 = true := by decide +kernel
private theorem opposite_15478_72 : block (paired face side) 15478 72 = true := by decide +kernel
private theorem opposite_15406_144 : block (paired face side) 15406 144 = true :=
  block_join (lo := 15406) (a := 72) (b := 72) opposite_15406_72 opposite_15478_72
private theorem opposite_15262_288 : block (paired face side) 15262 288 = true :=
  block_join (lo := 15262) (a := 144) (b := 144) opposite_15262_144 opposite_15406_144
private theorem opposite_14974_576 : block (paired face side) 14974 576 = true :=
  block_join (lo := 14974) (a := 288) (b := 288) opposite_14974_288 opposite_15262_288
private theorem opposite_15550_72 : block (paired face side) 15550 72 = true := by decide +kernel
private theorem opposite_15622_72 : block (paired face side) 15622 72 = true := by decide +kernel
private theorem opposite_15550_144 : block (paired face side) 15550 144 = true :=
  block_join (lo := 15550) (a := 72) (b := 72) opposite_15550_72 opposite_15622_72
private theorem opposite_15694_72 : block (paired face side) 15694 72 = true := by decide +kernel
private theorem opposite_15766_72 : block (paired face side) 15766 72 = true := by decide +kernel
private theorem opposite_15694_144 : block (paired face side) 15694 144 = true :=
  block_join (lo := 15694) (a := 72) (b := 72) opposite_15694_72 opposite_15766_72
private theorem opposite_15550_288 : block (paired face side) 15550 288 = true :=
  block_join (lo := 15550) (a := 144) (b := 144) opposite_15550_144 opposite_15694_144
private theorem opposite_15838_72 : block (paired face side) 15838 72 = true := by decide +kernel
private theorem opposite_15910_72 : block (paired face side) 15910 72 = true := by decide +kernel
private theorem opposite_15838_144 : block (paired face side) 15838 144 = true :=
  block_join (lo := 15838) (a := 72) (b := 72) opposite_15838_72 opposite_15910_72
private theorem opposite_15982_72 : block (paired face side) 15982 72 = true := by decide +kernel
private theorem opposite_16054_72 : block (paired face side) 16054 72 = true := by decide +kernel
private theorem opposite_15982_144 : block (paired face side) 15982 144 = true :=
  block_join (lo := 15982) (a := 72) (b := 72) opposite_15982_72 opposite_16054_72
private theorem opposite_15838_288 : block (paired face side) 15838 288 = true :=
  block_join (lo := 15838) (a := 144) (b := 144) opposite_15838_144 opposite_15982_144
private theorem opposite_15550_576 : block (paired face side) 15550 576 = true :=
  block_join (lo := 15550) (a := 288) (b := 288) opposite_15550_288 opposite_15838_288
private theorem opposite_14974_1152 : block (paired face side) 14974 1152 = true :=
  block_join (lo := 14974) (a := 576) (b := 576) opposite_14974_576 opposite_15550_576
private theorem opposite_13822_2304 : block (paired face side) 13822 2304 = true :=
  block_join (lo := 13822) (a := 1152) (b := 1152) opposite_13822_1152 opposite_14974_1152
private theorem opposite_16126_72 : block (paired face side) 16126 72 = true := by decide +kernel
private theorem opposite_16198_72 : block (paired face side) 16198 72 = true := by decide +kernel
private theorem opposite_16126_144 : block (paired face side) 16126 144 = true :=
  block_join (lo := 16126) (a := 72) (b := 72) opposite_16126_72 opposite_16198_72
private theorem opposite_16270_72 : block (paired face side) 16270 72 = true := by decide +kernel
private theorem opposite_16342_72 : block (paired face side) 16342 72 = true := by decide +kernel
private theorem opposite_16270_144 : block (paired face side) 16270 144 = true :=
  block_join (lo := 16270) (a := 72) (b := 72) opposite_16270_72 opposite_16342_72
private theorem opposite_16126_288 : block (paired face side) 16126 288 = true :=
  block_join (lo := 16126) (a := 144) (b := 144) opposite_16126_144 opposite_16270_144
private theorem opposite_16414_72 : block (paired face side) 16414 72 = true := by decide +kernel
private theorem opposite_16486_72 : block (paired face side) 16486 72 = true := by decide +kernel
private theorem opposite_16414_144 : block (paired face side) 16414 144 = true :=
  block_join (lo := 16414) (a := 72) (b := 72) opposite_16414_72 opposite_16486_72
private theorem opposite_16558_72 : block (paired face side) 16558 72 = true := by decide +kernel
private theorem opposite_16630_72 : block (paired face side) 16630 72 = true := by decide +kernel
private theorem opposite_16558_144 : block (paired face side) 16558 144 = true :=
  block_join (lo := 16558) (a := 72) (b := 72) opposite_16558_72 opposite_16630_72
private theorem opposite_16414_288 : block (paired face side) 16414 288 = true :=
  block_join (lo := 16414) (a := 144) (b := 144) opposite_16414_144 opposite_16558_144
private theorem opposite_16126_576 : block (paired face side) 16126 576 = true :=
  block_join (lo := 16126) (a := 288) (b := 288) opposite_16126_288 opposite_16414_288
private theorem opposite_16702_72 : block (paired face side) 16702 72 = true := by decide +kernel
private theorem opposite_16774_72 : block (paired face side) 16774 72 = true := by decide +kernel
private theorem opposite_16702_144 : block (paired face side) 16702 144 = true :=
  block_join (lo := 16702) (a := 72) (b := 72) opposite_16702_72 opposite_16774_72
private theorem opposite_16846_72 : block (paired face side) 16846 72 = true := by decide +kernel
private theorem opposite_16918_72 : block (paired face side) 16918 72 = true := by decide +kernel
private theorem opposite_16846_144 : block (paired face side) 16846 144 = true :=
  block_join (lo := 16846) (a := 72) (b := 72) opposite_16846_72 opposite_16918_72
private theorem opposite_16702_288 : block (paired face side) 16702 288 = true :=
  block_join (lo := 16702) (a := 144) (b := 144) opposite_16702_144 opposite_16846_144
private theorem opposite_16990_72 : block (paired face side) 16990 72 = true := by decide +kernel
private theorem opposite_17062_72 : block (paired face side) 17062 72 = true := by decide +kernel
private theorem opposite_16990_144 : block (paired face side) 16990 144 = true :=
  block_join (lo := 16990) (a := 72) (b := 72) opposite_16990_72 opposite_17062_72
private theorem opposite_17134_72 : block (paired face side) 17134 72 = true := by decide +kernel
private theorem opposite_17206_72 : block (paired face side) 17206 72 = true := by decide +kernel
private theorem opposite_17134_144 : block (paired face side) 17134 144 = true :=
  block_join (lo := 17134) (a := 72) (b := 72) opposite_17134_72 opposite_17206_72
private theorem opposite_16990_288 : block (paired face side) 16990 288 = true :=
  block_join (lo := 16990) (a := 144) (b := 144) opposite_16990_144 opposite_17134_144
private theorem opposite_16702_576 : block (paired face side) 16702 576 = true :=
  block_join (lo := 16702) (a := 288) (b := 288) opposite_16702_288 opposite_16990_288
private theorem opposite_16126_1152 : block (paired face side) 16126 1152 = true :=
  block_join (lo := 16126) (a := 576) (b := 576) opposite_16126_576 opposite_16702_576
private theorem opposite_17278_72 : block (paired face side) 17278 72 = true := by decide +kernel
private theorem opposite_17350_72 : block (paired face side) 17350 72 = true := by decide +kernel
private theorem opposite_17278_144 : block (paired face side) 17278 144 = true :=
  block_join (lo := 17278) (a := 72) (b := 72) opposite_17278_72 opposite_17350_72
private theorem opposite_17422_72 : block (paired face side) 17422 72 = true := by decide +kernel
private theorem opposite_17494_72 : block (paired face side) 17494 72 = true := by decide +kernel
private theorem opposite_17422_144 : block (paired face side) 17422 144 = true :=
  block_join (lo := 17422) (a := 72) (b := 72) opposite_17422_72 opposite_17494_72
private theorem opposite_17278_288 : block (paired face side) 17278 288 = true :=
  block_join (lo := 17278) (a := 144) (b := 144) opposite_17278_144 opposite_17422_144
private theorem opposite_17566_72 : block (paired face side) 17566 72 = true := by decide +kernel
private theorem opposite_17638_72 : block (paired face side) 17638 72 = true := by decide +kernel
private theorem opposite_17566_144 : block (paired face side) 17566 144 = true :=
  block_join (lo := 17566) (a := 72) (b := 72) opposite_17566_72 opposite_17638_72
private theorem opposite_17710_72 : block (paired face side) 17710 72 = true := by decide +kernel
private theorem opposite_17782_72 : block (paired face side) 17782 72 = true := by decide +kernel
private theorem opposite_17710_144 : block (paired face side) 17710 144 = true :=
  block_join (lo := 17710) (a := 72) (b := 72) opposite_17710_72 opposite_17782_72
private theorem opposite_17566_288 : block (paired face side) 17566 288 = true :=
  block_join (lo := 17566) (a := 144) (b := 144) opposite_17566_144 opposite_17710_144
private theorem opposite_17278_576 : block (paired face side) 17278 576 = true :=
  block_join (lo := 17278) (a := 288) (b := 288) opposite_17278_288 opposite_17566_288
private theorem opposite_17854_72 : block (paired face side) 17854 72 = true := by decide +kernel
private theorem opposite_17926_72 : block (paired face side) 17926 72 = true := by decide +kernel
private theorem opposite_17854_144 : block (paired face side) 17854 144 = true :=
  block_join (lo := 17854) (a := 72) (b := 72) opposite_17854_72 opposite_17926_72
private theorem opposite_17998_72 : block (paired face side) 17998 72 = true := by decide +kernel
private theorem opposite_18070_72 : block (paired face side) 18070 72 = true := by decide +kernel
private theorem opposite_17998_144 : block (paired face side) 17998 144 = true :=
  block_join (lo := 17998) (a := 72) (b := 72) opposite_17998_72 opposite_18070_72
private theorem opposite_17854_288 : block (paired face side) 17854 288 = true :=
  block_join (lo := 17854) (a := 144) (b := 144) opposite_17854_144 opposite_17998_144
private theorem opposite_18142_72 : block (paired face side) 18142 72 = true := by decide +kernel
private theorem opposite_18214_72 : block (paired face side) 18214 72 = true := by decide +kernel
private theorem opposite_18142_144 : block (paired face side) 18142 144 = true :=
  block_join (lo := 18142) (a := 72) (b := 72) opposite_18142_72 opposite_18214_72
private theorem opposite_18286_72 : block (paired face side) 18286 72 = true := by decide +kernel
private theorem opposite_18358_72 : block (paired face side) 18358 72 = true := by decide +kernel
private theorem opposite_18286_144 : block (paired face side) 18286 144 = true :=
  block_join (lo := 18286) (a := 72) (b := 72) opposite_18286_72 opposite_18358_72
private theorem opposite_18142_288 : block (paired face side) 18142 288 = true :=
  block_join (lo := 18142) (a := 144) (b := 144) opposite_18142_144 opposite_18286_144
private theorem opposite_17854_576 : block (paired face side) 17854 576 = true :=
  block_join (lo := 17854) (a := 288) (b := 288) opposite_17854_288 opposite_18142_288
private theorem opposite_17278_1152 : block (paired face side) 17278 1152 = true :=
  block_join (lo := 17278) (a := 576) (b := 576) opposite_17278_576 opposite_17854_576
private theorem opposite_16126_2304 : block (paired face side) 16126 2304 = true :=
  block_join (lo := 16126) (a := 1152) (b := 1152) opposite_16126_1152 opposite_17278_1152
private theorem opposite_13822_4608 : block (paired face side) 13822 4608 = true :=
  block_join (lo := 13822) (a := 2304) (b := 2304) opposite_13822_2304 opposite_16126_2304
private theorem opposite_9215_9215 : block (paired face side) 9215 9215 = true :=
  block_join (lo := 9215) (a := 4607) (b := 4608) opposite_9215_4607 opposite_13822_4608
private theorem opposite_0_18430 : block (paired face side) 0 18430 = true :=
  block_join (lo := 0) (a := 9215) (b := 9215) opposite_0_9215 opposite_9215_9215

theorem opposite : ∀ u, (paired face side) u = true := all_checked opposite_0_18430

end TensorFrontiers.TR10.Cubic.Instance

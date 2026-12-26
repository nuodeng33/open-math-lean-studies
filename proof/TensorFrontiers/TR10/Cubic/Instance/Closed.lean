module

public import TensorFrontiers.TR10.Cubic.Instance.Values
public import TensorFrontiers.TR10.Cubic.Upper.Check.Terms

/-! Three oriented triangles per tetrahedron and all collar constraints. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


private theorem closed_0_71 : block (Upper.Check.valid face fInt bInt near) 0 71 = true := by decide +kernel
private theorem closed_71_72 : block (Upper.Check.valid face fInt bInt near) 71 72 = true := by decide +kernel
private theorem closed_0_143 : block (Upper.Check.valid face fInt bInt near) 0 143 = true :=
  block_join (lo := 0) (a := 71) (b := 72) closed_0_71 closed_71_72
private theorem closed_143_72 : block (Upper.Check.valid face fInt bInt near) 143 72 = true := by decide +kernel
private theorem closed_215_72 : block (Upper.Check.valid face fInt bInt near) 215 72 = true := by decide +kernel
private theorem closed_143_144 : block (Upper.Check.valid face fInt bInt near) 143 144 = true :=
  block_join (lo := 143) (a := 72) (b := 72) closed_143_72 closed_215_72
private theorem closed_0_287 : block (Upper.Check.valid face fInt bInt near) 0 287 = true :=
  block_join (lo := 0) (a := 143) (b := 144) closed_0_143 closed_143_144
private theorem closed_287_72 : block (Upper.Check.valid face fInt bInt near) 287 72 = true := by decide +kernel
private theorem closed_359_72 : block (Upper.Check.valid face fInt bInt near) 359 72 = true := by decide +kernel
private theorem closed_287_144 : block (Upper.Check.valid face fInt bInt near) 287 144 = true :=
  block_join (lo := 287) (a := 72) (b := 72) closed_287_72 closed_359_72
private theorem closed_431_72 : block (Upper.Check.valid face fInt bInt near) 431 72 = true := by decide +kernel
private theorem closed_503_72 : block (Upper.Check.valid face fInt bInt near) 503 72 = true := by decide +kernel
private theorem closed_431_144 : block (Upper.Check.valid face fInt bInt near) 431 144 = true :=
  block_join (lo := 431) (a := 72) (b := 72) closed_431_72 closed_503_72
private theorem closed_287_288 : block (Upper.Check.valid face fInt bInt near) 287 288 = true :=
  block_join (lo := 287) (a := 144) (b := 144) closed_287_144 closed_431_144
private theorem closed_0_575 : block (Upper.Check.valid face fInt bInt near) 0 575 = true :=
  block_join (lo := 0) (a := 287) (b := 288) closed_0_287 closed_287_288
private theorem closed_575_72 : block (Upper.Check.valid face fInt bInt near) 575 72 = true := by decide +kernel
private theorem closed_647_72 : block (Upper.Check.valid face fInt bInt near) 647 72 = true := by decide +kernel
private theorem closed_575_144 : block (Upper.Check.valid face fInt bInt near) 575 144 = true :=
  block_join (lo := 575) (a := 72) (b := 72) closed_575_72 closed_647_72
private theorem closed_719_72 : block (Upper.Check.valid face fInt bInt near) 719 72 = true := by decide +kernel
private theorem closed_791_72 : block (Upper.Check.valid face fInt bInt near) 791 72 = true := by decide +kernel
private theorem closed_719_144 : block (Upper.Check.valid face fInt bInt near) 719 144 = true :=
  block_join (lo := 719) (a := 72) (b := 72) closed_719_72 closed_791_72
private theorem closed_575_288 : block (Upper.Check.valid face fInt bInt near) 575 288 = true :=
  block_join (lo := 575) (a := 144) (b := 144) closed_575_144 closed_719_144
private theorem closed_863_72 : block (Upper.Check.valid face fInt bInt near) 863 72 = true := by decide +kernel
private theorem closed_935_72 : block (Upper.Check.valid face fInt bInt near) 935 72 = true := by decide +kernel
private theorem closed_863_144 : block (Upper.Check.valid face fInt bInt near) 863 144 = true :=
  block_join (lo := 863) (a := 72) (b := 72) closed_863_72 closed_935_72
private theorem closed_1007_72 : block (Upper.Check.valid face fInt bInt near) 1007 72 = true := by decide +kernel
private theorem closed_1079_72 : block (Upper.Check.valid face fInt bInt near) 1079 72 = true := by decide +kernel
private theorem closed_1007_144 : block (Upper.Check.valid face fInt bInt near) 1007 144 = true :=
  block_join (lo := 1007) (a := 72) (b := 72) closed_1007_72 closed_1079_72
private theorem closed_863_288 : block (Upper.Check.valid face fInt bInt near) 863 288 = true :=
  block_join (lo := 863) (a := 144) (b := 144) closed_863_144 closed_1007_144
private theorem closed_575_576 : block (Upper.Check.valid face fInt bInt near) 575 576 = true :=
  block_join (lo := 575) (a := 288) (b := 288) closed_575_288 closed_863_288
private theorem closed_0_1151 : block (Upper.Check.valid face fInt bInt near) 0 1151 = true :=
  block_join (lo := 0) (a := 575) (b := 576) closed_0_575 closed_575_576
private theorem closed_1151_72 : block (Upper.Check.valid face fInt bInt near) 1151 72 = true := by decide +kernel
private theorem closed_1223_72 : block (Upper.Check.valid face fInt bInt near) 1223 72 = true := by decide +kernel
private theorem closed_1151_144 : block (Upper.Check.valid face fInt bInt near) 1151 144 = true :=
  block_join (lo := 1151) (a := 72) (b := 72) closed_1151_72 closed_1223_72
private theorem closed_1295_72 : block (Upper.Check.valid face fInt bInt near) 1295 72 = true := by decide +kernel
private theorem closed_1367_72 : block (Upper.Check.valid face fInt bInt near) 1367 72 = true := by decide +kernel
private theorem closed_1295_144 : block (Upper.Check.valid face fInt bInt near) 1295 144 = true :=
  block_join (lo := 1295) (a := 72) (b := 72) closed_1295_72 closed_1367_72
private theorem closed_1151_288 : block (Upper.Check.valid face fInt bInt near) 1151 288 = true :=
  block_join (lo := 1151) (a := 144) (b := 144) closed_1151_144 closed_1295_144
private theorem closed_1439_72 : block (Upper.Check.valid face fInt bInt near) 1439 72 = true := by decide +kernel
private theorem closed_1511_72 : block (Upper.Check.valid face fInt bInt near) 1511 72 = true := by decide +kernel
private theorem closed_1439_144 : block (Upper.Check.valid face fInt bInt near) 1439 144 = true :=
  block_join (lo := 1439) (a := 72) (b := 72) closed_1439_72 closed_1511_72
private theorem closed_1583_72 : block (Upper.Check.valid face fInt bInt near) 1583 72 = true := by decide +kernel
private theorem closed_1655_72 : block (Upper.Check.valid face fInt bInt near) 1655 72 = true := by decide +kernel
private theorem closed_1583_144 : block (Upper.Check.valid face fInt bInt near) 1583 144 = true :=
  block_join (lo := 1583) (a := 72) (b := 72) closed_1583_72 closed_1655_72
private theorem closed_1439_288 : block (Upper.Check.valid face fInt bInt near) 1439 288 = true :=
  block_join (lo := 1439) (a := 144) (b := 144) closed_1439_144 closed_1583_144
private theorem closed_1151_576 : block (Upper.Check.valid face fInt bInt near) 1151 576 = true :=
  block_join (lo := 1151) (a := 288) (b := 288) closed_1151_288 closed_1439_288
private theorem closed_1727_72 : block (Upper.Check.valid face fInt bInt near) 1727 72 = true := by decide +kernel
private theorem closed_1799_72 : block (Upper.Check.valid face fInt bInt near) 1799 72 = true := by decide +kernel
private theorem closed_1727_144 : block (Upper.Check.valid face fInt bInt near) 1727 144 = true :=
  block_join (lo := 1727) (a := 72) (b := 72) closed_1727_72 closed_1799_72
private theorem closed_1871_72 : block (Upper.Check.valid face fInt bInt near) 1871 72 = true := by decide +kernel
private theorem closed_1943_72 : block (Upper.Check.valid face fInt bInt near) 1943 72 = true := by decide +kernel
private theorem closed_1871_144 : block (Upper.Check.valid face fInt bInt near) 1871 144 = true :=
  block_join (lo := 1871) (a := 72) (b := 72) closed_1871_72 closed_1943_72
private theorem closed_1727_288 : block (Upper.Check.valid face fInt bInt near) 1727 288 = true :=
  block_join (lo := 1727) (a := 144) (b := 144) closed_1727_144 closed_1871_144
private theorem closed_2015_72 : block (Upper.Check.valid face fInt bInt near) 2015 72 = true := by decide +kernel
private theorem closed_2087_72 : block (Upper.Check.valid face fInt bInt near) 2087 72 = true := by decide +kernel
private theorem closed_2015_144 : block (Upper.Check.valid face fInt bInt near) 2015 144 = true :=
  block_join (lo := 2015) (a := 72) (b := 72) closed_2015_72 closed_2087_72
private theorem closed_2159_72 : block (Upper.Check.valid face fInt bInt near) 2159 72 = true := by decide +kernel
private theorem closed_2231_72 : block (Upper.Check.valid face fInt bInt near) 2231 72 = true := by decide +kernel
private theorem closed_2159_144 : block (Upper.Check.valid face fInt bInt near) 2159 144 = true :=
  block_join (lo := 2159) (a := 72) (b := 72) closed_2159_72 closed_2231_72
private theorem closed_2015_288 : block (Upper.Check.valid face fInt bInt near) 2015 288 = true :=
  block_join (lo := 2015) (a := 144) (b := 144) closed_2015_144 closed_2159_144
private theorem closed_1727_576 : block (Upper.Check.valid face fInt bInt near) 1727 576 = true :=
  block_join (lo := 1727) (a := 288) (b := 288) closed_1727_288 closed_2015_288
private theorem closed_1151_1152 : block (Upper.Check.valid face fInt bInt near) 1151 1152 = true :=
  block_join (lo := 1151) (a := 576) (b := 576) closed_1151_576 closed_1727_576
private theorem closed_0_2303 : block (Upper.Check.valid face fInt bInt near) 0 2303 = true :=
  block_join (lo := 0) (a := 1151) (b := 1152) closed_0_1151 closed_1151_1152
private theorem closed_2303_72 : block (Upper.Check.valid face fInt bInt near) 2303 72 = true := by decide +kernel
private theorem closed_2375_72 : block (Upper.Check.valid face fInt bInt near) 2375 72 = true := by decide +kernel
private theorem closed_2303_144 : block (Upper.Check.valid face fInt bInt near) 2303 144 = true :=
  block_join (lo := 2303) (a := 72) (b := 72) closed_2303_72 closed_2375_72
private theorem closed_2447_72 : block (Upper.Check.valid face fInt bInt near) 2447 72 = true := by decide +kernel
private theorem closed_2519_72 : block (Upper.Check.valid face fInt bInt near) 2519 72 = true := by decide +kernel
private theorem closed_2447_144 : block (Upper.Check.valid face fInt bInt near) 2447 144 = true :=
  block_join (lo := 2447) (a := 72) (b := 72) closed_2447_72 closed_2519_72
private theorem closed_2303_288 : block (Upper.Check.valid face fInt bInt near) 2303 288 = true :=
  block_join (lo := 2303) (a := 144) (b := 144) closed_2303_144 closed_2447_144
private theorem closed_2591_72 : block (Upper.Check.valid face fInt bInt near) 2591 72 = true := by decide +kernel
private theorem closed_2663_72 : block (Upper.Check.valid face fInt bInt near) 2663 72 = true := by decide +kernel
private theorem closed_2591_144 : block (Upper.Check.valid face fInt bInt near) 2591 144 = true :=
  block_join (lo := 2591) (a := 72) (b := 72) closed_2591_72 closed_2663_72
private theorem closed_2735_72 : block (Upper.Check.valid face fInt bInt near) 2735 72 = true := by decide +kernel
private theorem closed_2807_72 : block (Upper.Check.valid face fInt bInt near) 2807 72 = true := by decide +kernel
private theorem closed_2735_144 : block (Upper.Check.valid face fInt bInt near) 2735 144 = true :=
  block_join (lo := 2735) (a := 72) (b := 72) closed_2735_72 closed_2807_72
private theorem closed_2591_288 : block (Upper.Check.valid face fInt bInt near) 2591 288 = true :=
  block_join (lo := 2591) (a := 144) (b := 144) closed_2591_144 closed_2735_144
private theorem closed_2303_576 : block (Upper.Check.valid face fInt bInt near) 2303 576 = true :=
  block_join (lo := 2303) (a := 288) (b := 288) closed_2303_288 closed_2591_288
private theorem closed_2879_72 : block (Upper.Check.valid face fInt bInt near) 2879 72 = true := by decide +kernel
private theorem closed_2951_72 : block (Upper.Check.valid face fInt bInt near) 2951 72 = true := by decide +kernel
private theorem closed_2879_144 : block (Upper.Check.valid face fInt bInt near) 2879 144 = true :=
  block_join (lo := 2879) (a := 72) (b := 72) closed_2879_72 closed_2951_72
private theorem closed_3023_72 : block (Upper.Check.valid face fInt bInt near) 3023 72 = true := by decide +kernel
private theorem closed_3095_72 : block (Upper.Check.valid face fInt bInt near) 3095 72 = true := by decide +kernel
private theorem closed_3023_144 : block (Upper.Check.valid face fInt bInt near) 3023 144 = true :=
  block_join (lo := 3023) (a := 72) (b := 72) closed_3023_72 closed_3095_72
private theorem closed_2879_288 : block (Upper.Check.valid face fInt bInt near) 2879 288 = true :=
  block_join (lo := 2879) (a := 144) (b := 144) closed_2879_144 closed_3023_144
private theorem closed_3167_72 : block (Upper.Check.valid face fInt bInt near) 3167 72 = true := by decide +kernel
private theorem closed_3239_72 : block (Upper.Check.valid face fInt bInt near) 3239 72 = true := by decide +kernel
private theorem closed_3167_144 : block (Upper.Check.valid face fInt bInt near) 3167 144 = true :=
  block_join (lo := 3167) (a := 72) (b := 72) closed_3167_72 closed_3239_72
private theorem closed_3311_72 : block (Upper.Check.valid face fInt bInt near) 3311 72 = true := by decide +kernel
private theorem closed_3383_72 : block (Upper.Check.valid face fInt bInt near) 3383 72 = true := by decide +kernel
private theorem closed_3311_144 : block (Upper.Check.valid face fInt bInt near) 3311 144 = true :=
  block_join (lo := 3311) (a := 72) (b := 72) closed_3311_72 closed_3383_72
private theorem closed_3167_288 : block (Upper.Check.valid face fInt bInt near) 3167 288 = true :=
  block_join (lo := 3167) (a := 144) (b := 144) closed_3167_144 closed_3311_144
private theorem closed_2879_576 : block (Upper.Check.valid face fInt bInt near) 2879 576 = true :=
  block_join (lo := 2879) (a := 288) (b := 288) closed_2879_288 closed_3167_288
private theorem closed_2303_1152 : block (Upper.Check.valid face fInt bInt near) 2303 1152 = true :=
  block_join (lo := 2303) (a := 576) (b := 576) closed_2303_576 closed_2879_576
private theorem closed_3455_72 : block (Upper.Check.valid face fInt bInt near) 3455 72 = true := by decide +kernel
private theorem closed_3527_72 : block (Upper.Check.valid face fInt bInt near) 3527 72 = true := by decide +kernel
private theorem closed_3455_144 : block (Upper.Check.valid face fInt bInt near) 3455 144 = true :=
  block_join (lo := 3455) (a := 72) (b := 72) closed_3455_72 closed_3527_72
private theorem closed_3599_72 : block (Upper.Check.valid face fInt bInt near) 3599 72 = true := by decide +kernel
private theorem closed_3671_72 : block (Upper.Check.valid face fInt bInt near) 3671 72 = true := by decide +kernel
private theorem closed_3599_144 : block (Upper.Check.valid face fInt bInt near) 3599 144 = true :=
  block_join (lo := 3599) (a := 72) (b := 72) closed_3599_72 closed_3671_72
private theorem closed_3455_288 : block (Upper.Check.valid face fInt bInt near) 3455 288 = true :=
  block_join (lo := 3455) (a := 144) (b := 144) closed_3455_144 closed_3599_144
private theorem closed_3743_72 : block (Upper.Check.valid face fInt bInt near) 3743 72 = true := by decide +kernel
private theorem closed_3815_72 : block (Upper.Check.valid face fInt bInt near) 3815 72 = true := by decide +kernel
private theorem closed_3743_144 : block (Upper.Check.valid face fInt bInt near) 3743 144 = true :=
  block_join (lo := 3743) (a := 72) (b := 72) closed_3743_72 closed_3815_72
private theorem closed_3887_72 : block (Upper.Check.valid face fInt bInt near) 3887 72 = true := by decide +kernel
private theorem closed_3959_72 : block (Upper.Check.valid face fInt bInt near) 3959 72 = true := by decide +kernel
private theorem closed_3887_144 : block (Upper.Check.valid face fInt bInt near) 3887 144 = true :=
  block_join (lo := 3887) (a := 72) (b := 72) closed_3887_72 closed_3959_72
private theorem closed_3743_288 : block (Upper.Check.valid face fInt bInt near) 3743 288 = true :=
  block_join (lo := 3743) (a := 144) (b := 144) closed_3743_144 closed_3887_144
private theorem closed_3455_576 : block (Upper.Check.valid face fInt bInt near) 3455 576 = true :=
  block_join (lo := 3455) (a := 288) (b := 288) closed_3455_288 closed_3743_288
private theorem closed_4031_72 : block (Upper.Check.valid face fInt bInt near) 4031 72 = true := by decide +kernel
private theorem closed_4103_72 : block (Upper.Check.valid face fInt bInt near) 4103 72 = true := by decide +kernel
private theorem closed_4031_144 : block (Upper.Check.valid face fInt bInt near) 4031 144 = true :=
  block_join (lo := 4031) (a := 72) (b := 72) closed_4031_72 closed_4103_72
private theorem closed_4175_72 : block (Upper.Check.valid face fInt bInt near) 4175 72 = true := by decide +kernel
private theorem closed_4247_72 : block (Upper.Check.valid face fInt bInt near) 4247 72 = true := by decide +kernel
private theorem closed_4175_144 : block (Upper.Check.valid face fInt bInt near) 4175 144 = true :=
  block_join (lo := 4175) (a := 72) (b := 72) closed_4175_72 closed_4247_72
private theorem closed_4031_288 : block (Upper.Check.valid face fInt bInt near) 4031 288 = true :=
  block_join (lo := 4031) (a := 144) (b := 144) closed_4031_144 closed_4175_144
private theorem closed_4319_72 : block (Upper.Check.valid face fInt bInt near) 4319 72 = true := by decide +kernel
private theorem closed_4391_72 : block (Upper.Check.valid face fInt bInt near) 4391 72 = true := by decide +kernel
private theorem closed_4319_144 : block (Upper.Check.valid face fInt bInt near) 4319 144 = true :=
  block_join (lo := 4319) (a := 72) (b := 72) closed_4319_72 closed_4391_72
private theorem closed_4463_72 : block (Upper.Check.valid face fInt bInt near) 4463 72 = true := by decide +kernel
private theorem closed_4535_72 : block (Upper.Check.valid face fInt bInt near) 4535 72 = true := by decide +kernel
private theorem closed_4463_144 : block (Upper.Check.valid face fInt bInt near) 4463 144 = true :=
  block_join (lo := 4463) (a := 72) (b := 72) closed_4463_72 closed_4535_72
private theorem closed_4319_288 : block (Upper.Check.valid face fInt bInt near) 4319 288 = true :=
  block_join (lo := 4319) (a := 144) (b := 144) closed_4319_144 closed_4463_144
private theorem closed_4031_576 : block (Upper.Check.valid face fInt bInt near) 4031 576 = true :=
  block_join (lo := 4031) (a := 288) (b := 288) closed_4031_288 closed_4319_288
private theorem closed_3455_1152 : block (Upper.Check.valid face fInt bInt near) 3455 1152 = true :=
  block_join (lo := 3455) (a := 576) (b := 576) closed_3455_576 closed_4031_576
private theorem closed_2303_2304 : block (Upper.Check.valid face fInt bInt near) 2303 2304 = true :=
  block_join (lo := 2303) (a := 1152) (b := 1152) closed_2303_1152 closed_3455_1152
private theorem closed_0_4607 : block (Upper.Check.valid face fInt bInt near) 0 4607 = true :=
  block_join (lo := 0) (a := 2303) (b := 2304) closed_0_2303 closed_2303_2304
private theorem closed_4607_72 : block (Upper.Check.valid face fInt bInt near) 4607 72 = true := by decide +kernel
private theorem closed_4679_72 : block (Upper.Check.valid face fInt bInt near) 4679 72 = true := by decide +kernel
private theorem closed_4607_144 : block (Upper.Check.valid face fInt bInt near) 4607 144 = true :=
  block_join (lo := 4607) (a := 72) (b := 72) closed_4607_72 closed_4679_72
private theorem closed_4751_72 : block (Upper.Check.valid face fInt bInt near) 4751 72 = true := by decide +kernel
private theorem closed_4823_72 : block (Upper.Check.valid face fInt bInt near) 4823 72 = true := by decide +kernel
private theorem closed_4751_144 : block (Upper.Check.valid face fInt bInt near) 4751 144 = true :=
  block_join (lo := 4751) (a := 72) (b := 72) closed_4751_72 closed_4823_72
private theorem closed_4607_288 : block (Upper.Check.valid face fInt bInt near) 4607 288 = true :=
  block_join (lo := 4607) (a := 144) (b := 144) closed_4607_144 closed_4751_144
private theorem closed_4895_72 : block (Upper.Check.valid face fInt bInt near) 4895 72 = true := by decide +kernel
private theorem closed_4967_72 : block (Upper.Check.valid face fInt bInt near) 4967 72 = true := by decide +kernel
private theorem closed_4895_144 : block (Upper.Check.valid face fInt bInt near) 4895 144 = true :=
  block_join (lo := 4895) (a := 72) (b := 72) closed_4895_72 closed_4967_72
private theorem closed_5039_72 : block (Upper.Check.valid face fInt bInt near) 5039 72 = true := by decide +kernel
private theorem closed_5111_72 : block (Upper.Check.valid face fInt bInt near) 5111 72 = true := by decide +kernel
private theorem closed_5039_144 : block (Upper.Check.valid face fInt bInt near) 5039 144 = true :=
  block_join (lo := 5039) (a := 72) (b := 72) closed_5039_72 closed_5111_72
private theorem closed_4895_288 : block (Upper.Check.valid face fInt bInt near) 4895 288 = true :=
  block_join (lo := 4895) (a := 144) (b := 144) closed_4895_144 closed_5039_144
private theorem closed_4607_576 : block (Upper.Check.valid face fInt bInt near) 4607 576 = true :=
  block_join (lo := 4607) (a := 288) (b := 288) closed_4607_288 closed_4895_288
private theorem closed_5183_72 : block (Upper.Check.valid face fInt bInt near) 5183 72 = true := by decide +kernel
private theorem closed_5255_72 : block (Upper.Check.valid face fInt bInt near) 5255 72 = true := by decide +kernel
private theorem closed_5183_144 : block (Upper.Check.valid face fInt bInt near) 5183 144 = true :=
  block_join (lo := 5183) (a := 72) (b := 72) closed_5183_72 closed_5255_72
private theorem closed_5327_72 : block (Upper.Check.valid face fInt bInt near) 5327 72 = true := by decide +kernel
private theorem closed_5399_72 : block (Upper.Check.valid face fInt bInt near) 5399 72 = true := by decide +kernel
private theorem closed_5327_144 : block (Upper.Check.valid face fInt bInt near) 5327 144 = true :=
  block_join (lo := 5327) (a := 72) (b := 72) closed_5327_72 closed_5399_72
private theorem closed_5183_288 : block (Upper.Check.valid face fInt bInt near) 5183 288 = true :=
  block_join (lo := 5183) (a := 144) (b := 144) closed_5183_144 closed_5327_144
private theorem closed_5471_72 : block (Upper.Check.valid face fInt bInt near) 5471 72 = true := by decide +kernel
private theorem closed_5543_72 : block (Upper.Check.valid face fInt bInt near) 5543 72 = true := by decide +kernel
private theorem closed_5471_144 : block (Upper.Check.valid face fInt bInt near) 5471 144 = true :=
  block_join (lo := 5471) (a := 72) (b := 72) closed_5471_72 closed_5543_72
private theorem closed_5615_72 : block (Upper.Check.valid face fInt bInt near) 5615 72 = true := by decide +kernel
private theorem closed_5687_72 : block (Upper.Check.valid face fInt bInt near) 5687 72 = true := by decide +kernel
private theorem closed_5615_144 : block (Upper.Check.valid face fInt bInt near) 5615 144 = true :=
  block_join (lo := 5615) (a := 72) (b := 72) closed_5615_72 closed_5687_72
private theorem closed_5471_288 : block (Upper.Check.valid face fInt bInt near) 5471 288 = true :=
  block_join (lo := 5471) (a := 144) (b := 144) closed_5471_144 closed_5615_144
private theorem closed_5183_576 : block (Upper.Check.valid face fInt bInt near) 5183 576 = true :=
  block_join (lo := 5183) (a := 288) (b := 288) closed_5183_288 closed_5471_288
private theorem closed_4607_1152 : block (Upper.Check.valid face fInt bInt near) 4607 1152 = true :=
  block_join (lo := 4607) (a := 576) (b := 576) closed_4607_576 closed_5183_576
private theorem closed_5759_72 : block (Upper.Check.valid face fInt bInt near) 5759 72 = true := by decide +kernel
private theorem closed_5831_72 : block (Upper.Check.valid face fInt bInt near) 5831 72 = true := by decide +kernel
private theorem closed_5759_144 : block (Upper.Check.valid face fInt bInt near) 5759 144 = true :=
  block_join (lo := 5759) (a := 72) (b := 72) closed_5759_72 closed_5831_72
private theorem closed_5903_72 : block (Upper.Check.valid face fInt bInt near) 5903 72 = true := by decide +kernel
private theorem closed_5975_72 : block (Upper.Check.valid face fInt bInt near) 5975 72 = true := by decide +kernel
private theorem closed_5903_144 : block (Upper.Check.valid face fInt bInt near) 5903 144 = true :=
  block_join (lo := 5903) (a := 72) (b := 72) closed_5903_72 closed_5975_72
private theorem closed_5759_288 : block (Upper.Check.valid face fInt bInt near) 5759 288 = true :=
  block_join (lo := 5759) (a := 144) (b := 144) closed_5759_144 closed_5903_144
private theorem closed_6047_72 : block (Upper.Check.valid face fInt bInt near) 6047 72 = true := by decide +kernel
private theorem closed_6119_72 : block (Upper.Check.valid face fInt bInt near) 6119 72 = true := by decide +kernel
private theorem closed_6047_144 : block (Upper.Check.valid face fInt bInt near) 6047 144 = true :=
  block_join (lo := 6047) (a := 72) (b := 72) closed_6047_72 closed_6119_72
private theorem closed_6191_72 : block (Upper.Check.valid face fInt bInt near) 6191 72 = true := by decide +kernel
private theorem closed_6263_72 : block (Upper.Check.valid face fInt bInt near) 6263 72 = true := by decide +kernel
private theorem closed_6191_144 : block (Upper.Check.valid face fInt bInt near) 6191 144 = true :=
  block_join (lo := 6191) (a := 72) (b := 72) closed_6191_72 closed_6263_72
private theorem closed_6047_288 : block (Upper.Check.valid face fInt bInt near) 6047 288 = true :=
  block_join (lo := 6047) (a := 144) (b := 144) closed_6047_144 closed_6191_144
private theorem closed_5759_576 : block (Upper.Check.valid face fInt bInt near) 5759 576 = true :=
  block_join (lo := 5759) (a := 288) (b := 288) closed_5759_288 closed_6047_288
private theorem closed_6335_72 : block (Upper.Check.valid face fInt bInt near) 6335 72 = true := by decide +kernel
private theorem closed_6407_72 : block (Upper.Check.valid face fInt bInt near) 6407 72 = true := by decide +kernel
private theorem closed_6335_144 : block (Upper.Check.valid face fInt bInt near) 6335 144 = true :=
  block_join (lo := 6335) (a := 72) (b := 72) closed_6335_72 closed_6407_72
private theorem closed_6479_72 : block (Upper.Check.valid face fInt bInt near) 6479 72 = true := by decide +kernel
private theorem closed_6551_72 : block (Upper.Check.valid face fInt bInt near) 6551 72 = true := by decide +kernel
private theorem closed_6479_144 : block (Upper.Check.valid face fInt bInt near) 6479 144 = true :=
  block_join (lo := 6479) (a := 72) (b := 72) closed_6479_72 closed_6551_72
private theorem closed_6335_288 : block (Upper.Check.valid face fInt bInt near) 6335 288 = true :=
  block_join (lo := 6335) (a := 144) (b := 144) closed_6335_144 closed_6479_144
private theorem closed_6623_72 : block (Upper.Check.valid face fInt bInt near) 6623 72 = true := by decide +kernel
private theorem closed_6695_72 : block (Upper.Check.valid face fInt bInt near) 6695 72 = true := by decide +kernel
private theorem closed_6623_144 : block (Upper.Check.valid face fInt bInt near) 6623 144 = true :=
  block_join (lo := 6623) (a := 72) (b := 72) closed_6623_72 closed_6695_72
private theorem closed_6767_72 : block (Upper.Check.valid face fInt bInt near) 6767 72 = true := by decide +kernel
private theorem closed_6839_72 : block (Upper.Check.valid face fInt bInt near) 6839 72 = true := by decide +kernel
private theorem closed_6767_144 : block (Upper.Check.valid face fInt bInt near) 6767 144 = true :=
  block_join (lo := 6767) (a := 72) (b := 72) closed_6767_72 closed_6839_72
private theorem closed_6623_288 : block (Upper.Check.valid face fInt bInt near) 6623 288 = true :=
  block_join (lo := 6623) (a := 144) (b := 144) closed_6623_144 closed_6767_144
private theorem closed_6335_576 : block (Upper.Check.valid face fInt bInt near) 6335 576 = true :=
  block_join (lo := 6335) (a := 288) (b := 288) closed_6335_288 closed_6623_288
private theorem closed_5759_1152 : block (Upper.Check.valid face fInt bInt near) 5759 1152 = true :=
  block_join (lo := 5759) (a := 576) (b := 576) closed_5759_576 closed_6335_576
private theorem closed_4607_2304 : block (Upper.Check.valid face fInt bInt near) 4607 2304 = true :=
  block_join (lo := 4607) (a := 1152) (b := 1152) closed_4607_1152 closed_5759_1152
private theorem closed_6911_72 : block (Upper.Check.valid face fInt bInt near) 6911 72 = true := by decide +kernel
private theorem closed_6983_72 : block (Upper.Check.valid face fInt bInt near) 6983 72 = true := by decide +kernel
private theorem closed_6911_144 : block (Upper.Check.valid face fInt bInt near) 6911 144 = true :=
  block_join (lo := 6911) (a := 72) (b := 72) closed_6911_72 closed_6983_72
private theorem closed_7055_72 : block (Upper.Check.valid face fInt bInt near) 7055 72 = true := by decide +kernel
private theorem closed_7127_72 : block (Upper.Check.valid face fInt bInt near) 7127 72 = true := by decide +kernel
private theorem closed_7055_144 : block (Upper.Check.valid face fInt bInt near) 7055 144 = true :=
  block_join (lo := 7055) (a := 72) (b := 72) closed_7055_72 closed_7127_72
private theorem closed_6911_288 : block (Upper.Check.valid face fInt bInt near) 6911 288 = true :=
  block_join (lo := 6911) (a := 144) (b := 144) closed_6911_144 closed_7055_144
private theorem closed_7199_72 : block (Upper.Check.valid face fInt bInt near) 7199 72 = true := by decide +kernel
private theorem closed_7271_72 : block (Upper.Check.valid face fInt bInt near) 7271 72 = true := by decide +kernel
private theorem closed_7199_144 : block (Upper.Check.valid face fInt bInt near) 7199 144 = true :=
  block_join (lo := 7199) (a := 72) (b := 72) closed_7199_72 closed_7271_72
private theorem closed_7343_72 : block (Upper.Check.valid face fInt bInt near) 7343 72 = true := by decide +kernel
private theorem closed_7415_72 : block (Upper.Check.valid face fInt bInt near) 7415 72 = true := by decide +kernel
private theorem closed_7343_144 : block (Upper.Check.valid face fInt bInt near) 7343 144 = true :=
  block_join (lo := 7343) (a := 72) (b := 72) closed_7343_72 closed_7415_72
private theorem closed_7199_288 : block (Upper.Check.valid face fInt bInt near) 7199 288 = true :=
  block_join (lo := 7199) (a := 144) (b := 144) closed_7199_144 closed_7343_144
private theorem closed_6911_576 : block (Upper.Check.valid face fInt bInt near) 6911 576 = true :=
  block_join (lo := 6911) (a := 288) (b := 288) closed_6911_288 closed_7199_288
private theorem closed_7487_72 : block (Upper.Check.valid face fInt bInt near) 7487 72 = true := by decide +kernel
private theorem closed_7559_72 : block (Upper.Check.valid face fInt bInt near) 7559 72 = true := by decide +kernel
private theorem closed_7487_144 : block (Upper.Check.valid face fInt bInt near) 7487 144 = true :=
  block_join (lo := 7487) (a := 72) (b := 72) closed_7487_72 closed_7559_72
private theorem closed_7631_72 : block (Upper.Check.valid face fInt bInt near) 7631 72 = true := by decide +kernel
private theorem closed_7703_72 : block (Upper.Check.valid face fInt bInt near) 7703 72 = true := by decide +kernel
private theorem closed_7631_144 : block (Upper.Check.valid face fInt bInt near) 7631 144 = true :=
  block_join (lo := 7631) (a := 72) (b := 72) closed_7631_72 closed_7703_72
private theorem closed_7487_288 : block (Upper.Check.valid face fInt bInt near) 7487 288 = true :=
  block_join (lo := 7487) (a := 144) (b := 144) closed_7487_144 closed_7631_144
private theorem closed_7775_72 : block (Upper.Check.valid face fInt bInt near) 7775 72 = true := by decide +kernel
private theorem closed_7847_72 : block (Upper.Check.valid face fInt bInt near) 7847 72 = true := by decide +kernel
private theorem closed_7775_144 : block (Upper.Check.valid face fInt bInt near) 7775 144 = true :=
  block_join (lo := 7775) (a := 72) (b := 72) closed_7775_72 closed_7847_72
private theorem closed_7919_72 : block (Upper.Check.valid face fInt bInt near) 7919 72 = true := by decide +kernel
private theorem closed_7991_72 : block (Upper.Check.valid face fInt bInt near) 7991 72 = true := by decide +kernel
private theorem closed_7919_144 : block (Upper.Check.valid face fInt bInt near) 7919 144 = true :=
  block_join (lo := 7919) (a := 72) (b := 72) closed_7919_72 closed_7991_72
private theorem closed_7775_288 : block (Upper.Check.valid face fInt bInt near) 7775 288 = true :=
  block_join (lo := 7775) (a := 144) (b := 144) closed_7775_144 closed_7919_144
private theorem closed_7487_576 : block (Upper.Check.valid face fInt bInt near) 7487 576 = true :=
  block_join (lo := 7487) (a := 288) (b := 288) closed_7487_288 closed_7775_288
private theorem closed_6911_1152 : block (Upper.Check.valid face fInt bInt near) 6911 1152 = true :=
  block_join (lo := 6911) (a := 576) (b := 576) closed_6911_576 closed_7487_576
private theorem closed_8063_72 : block (Upper.Check.valid face fInt bInt near) 8063 72 = true := by decide +kernel
private theorem closed_8135_72 : block (Upper.Check.valid face fInt bInt near) 8135 72 = true := by decide +kernel
private theorem closed_8063_144 : block (Upper.Check.valid face fInt bInt near) 8063 144 = true :=
  block_join (lo := 8063) (a := 72) (b := 72) closed_8063_72 closed_8135_72
private theorem closed_8207_72 : block (Upper.Check.valid face fInt bInt near) 8207 72 = true := by decide +kernel
private theorem closed_8279_72 : block (Upper.Check.valid face fInt bInt near) 8279 72 = true := by decide +kernel
private theorem closed_8207_144 : block (Upper.Check.valid face fInt bInt near) 8207 144 = true :=
  block_join (lo := 8207) (a := 72) (b := 72) closed_8207_72 closed_8279_72
private theorem closed_8063_288 : block (Upper.Check.valid face fInt bInt near) 8063 288 = true :=
  block_join (lo := 8063) (a := 144) (b := 144) closed_8063_144 closed_8207_144
private theorem closed_8351_72 : block (Upper.Check.valid face fInt bInt near) 8351 72 = true := by decide +kernel
private theorem closed_8423_72 : block (Upper.Check.valid face fInt bInt near) 8423 72 = true := by decide +kernel
private theorem closed_8351_144 : block (Upper.Check.valid face fInt bInt near) 8351 144 = true :=
  block_join (lo := 8351) (a := 72) (b := 72) closed_8351_72 closed_8423_72
private theorem closed_8495_72 : block (Upper.Check.valid face fInt bInt near) 8495 72 = true := by decide +kernel
private theorem closed_8567_72 : block (Upper.Check.valid face fInt bInt near) 8567 72 = true := by decide +kernel
private theorem closed_8495_144 : block (Upper.Check.valid face fInt bInt near) 8495 144 = true :=
  block_join (lo := 8495) (a := 72) (b := 72) closed_8495_72 closed_8567_72
private theorem closed_8351_288 : block (Upper.Check.valid face fInt bInt near) 8351 288 = true :=
  block_join (lo := 8351) (a := 144) (b := 144) closed_8351_144 closed_8495_144
private theorem closed_8063_576 : block (Upper.Check.valid face fInt bInt near) 8063 576 = true :=
  block_join (lo := 8063) (a := 288) (b := 288) closed_8063_288 closed_8351_288
private theorem closed_8639_72 : block (Upper.Check.valid face fInt bInt near) 8639 72 = true := by decide +kernel
private theorem closed_8711_72 : block (Upper.Check.valid face fInt bInt near) 8711 72 = true := by decide +kernel
private theorem closed_8639_144 : block (Upper.Check.valid face fInt bInt near) 8639 144 = true :=
  block_join (lo := 8639) (a := 72) (b := 72) closed_8639_72 closed_8711_72
private theorem closed_8783_72 : block (Upper.Check.valid face fInt bInt near) 8783 72 = true := by decide +kernel
private theorem closed_8855_72 : block (Upper.Check.valid face fInt bInt near) 8855 72 = true := by decide +kernel
private theorem closed_8783_144 : block (Upper.Check.valid face fInt bInt near) 8783 144 = true :=
  block_join (lo := 8783) (a := 72) (b := 72) closed_8783_72 closed_8855_72
private theorem closed_8639_288 : block (Upper.Check.valid face fInt bInt near) 8639 288 = true :=
  block_join (lo := 8639) (a := 144) (b := 144) closed_8639_144 closed_8783_144
private theorem closed_8927_72 : block (Upper.Check.valid face fInt bInt near) 8927 72 = true := by decide +kernel
private theorem closed_8999_72 : block (Upper.Check.valid face fInt bInt near) 8999 72 = true := by decide +kernel
private theorem closed_8927_144 : block (Upper.Check.valid face fInt bInt near) 8927 144 = true :=
  block_join (lo := 8927) (a := 72) (b := 72) closed_8927_72 closed_8999_72
private theorem closed_9071_72 : block (Upper.Check.valid face fInt bInt near) 9071 72 = true := by decide +kernel
private theorem closed_9143_72 : block (Upper.Check.valid face fInt bInt near) 9143 72 = true := by decide +kernel
private theorem closed_9071_144 : block (Upper.Check.valid face fInt bInt near) 9071 144 = true :=
  block_join (lo := 9071) (a := 72) (b := 72) closed_9071_72 closed_9143_72
private theorem closed_8927_288 : block (Upper.Check.valid face fInt bInt near) 8927 288 = true :=
  block_join (lo := 8927) (a := 144) (b := 144) closed_8927_144 closed_9071_144
private theorem closed_8639_576 : block (Upper.Check.valid face fInt bInt near) 8639 576 = true :=
  block_join (lo := 8639) (a := 288) (b := 288) closed_8639_288 closed_8927_288
private theorem closed_8063_1152 : block (Upper.Check.valid face fInt bInt near) 8063 1152 = true :=
  block_join (lo := 8063) (a := 576) (b := 576) closed_8063_576 closed_8639_576
private theorem closed_6911_2304 : block (Upper.Check.valid face fInt bInt near) 6911 2304 = true :=
  block_join (lo := 6911) (a := 1152) (b := 1152) closed_6911_1152 closed_8063_1152
private theorem closed_4607_4608 : block (Upper.Check.valid face fInt bInt near) 4607 4608 = true :=
  block_join (lo := 4607) (a := 2304) (b := 2304) closed_4607_2304 closed_6911_2304
private theorem closed_0_9215 : block (Upper.Check.valid face fInt bInt near) 0 9215 = true :=
  block_join (lo := 0) (a := 4607) (b := 4608) closed_0_4607 closed_4607_4608

theorem closed : ∀ u, (Upper.Check.valid face fInt bInt near) u = true := all_checked closed_0_9215

end TensorFrontiers.TR10.Cubic.Instance

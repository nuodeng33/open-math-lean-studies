module

public import TensorFrontiers.TR10.Cubic.Instance.Atlas

/-! Kernel check of the tetra tables. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

open Normalize.Sparse

private theorem dual_tetra_0_35 : block (tetraOk dualG dualC dualD face) 0 35 = true := by decide +kernel
private theorem dual_tetra_35_36 : block (tetraOk dualG dualC dualD face) 35 36 = true := by decide +kernel
private theorem dual_tetra_0_71 : block (tetraOk dualG dualC dualD face) 0 71 = true :=
  block_join (lo := 0) (a := 35) (b := 36) dual_tetra_0_35 dual_tetra_35_36
private theorem dual_tetra_71_36 : block (tetraOk dualG dualC dualD face) 71 36 = true := by decide +kernel
private theorem dual_tetra_107_36 : block (tetraOk dualG dualC dualD face) 107 36 = true := by decide +kernel
private theorem dual_tetra_71_72 : block (tetraOk dualG dualC dualD face) 71 72 = true :=
  block_join (lo := 71) (a := 36) (b := 36) dual_tetra_71_36 dual_tetra_107_36
private theorem dual_tetra_0_143 : block (tetraOk dualG dualC dualD face) 0 143 = true :=
  block_join (lo := 0) (a := 71) (b := 72) dual_tetra_0_71 dual_tetra_71_72
private theorem dual_tetra_143_36 : block (tetraOk dualG dualC dualD face) 143 36 = true := by decide +kernel
private theorem dual_tetra_179_36 : block (tetraOk dualG dualC dualD face) 179 36 = true := by decide +kernel
private theorem dual_tetra_143_72 : block (tetraOk dualG dualC dualD face) 143 72 = true :=
  block_join (lo := 143) (a := 36) (b := 36) dual_tetra_143_36 dual_tetra_179_36
private theorem dual_tetra_215_36 : block (tetraOk dualG dualC dualD face) 215 36 = true := by decide +kernel
private theorem dual_tetra_251_36 : block (tetraOk dualG dualC dualD face) 251 36 = true := by decide +kernel
private theorem dual_tetra_215_72 : block (tetraOk dualG dualC dualD face) 215 72 = true :=
  block_join (lo := 215) (a := 36) (b := 36) dual_tetra_215_36 dual_tetra_251_36
private theorem dual_tetra_143_144 : block (tetraOk dualG dualC dualD face) 143 144 = true :=
  block_join (lo := 143) (a := 72) (b := 72) dual_tetra_143_72 dual_tetra_215_72
private theorem dual_tetra_0_287 : block (tetraOk dualG dualC dualD face) 0 287 = true :=
  block_join (lo := 0) (a := 143) (b := 144) dual_tetra_0_143 dual_tetra_143_144
private theorem dual_tetra_287_36 : block (tetraOk dualG dualC dualD face) 287 36 = true := by decide +kernel
private theorem dual_tetra_323_36 : block (tetraOk dualG dualC dualD face) 323 36 = true := by decide +kernel
private theorem dual_tetra_287_72 : block (tetraOk dualG dualC dualD face) 287 72 = true :=
  block_join (lo := 287) (a := 36) (b := 36) dual_tetra_287_36 dual_tetra_323_36
private theorem dual_tetra_359_36 : block (tetraOk dualG dualC dualD face) 359 36 = true := by decide +kernel
private theorem dual_tetra_395_36 : block (tetraOk dualG dualC dualD face) 395 36 = true := by decide +kernel
private theorem dual_tetra_359_72 : block (tetraOk dualG dualC dualD face) 359 72 = true :=
  block_join (lo := 359) (a := 36) (b := 36) dual_tetra_359_36 dual_tetra_395_36
private theorem dual_tetra_287_144 : block (tetraOk dualG dualC dualD face) 287 144 = true :=
  block_join (lo := 287) (a := 72) (b := 72) dual_tetra_287_72 dual_tetra_359_72
private theorem dual_tetra_431_36 : block (tetraOk dualG dualC dualD face) 431 36 = true := by decide +kernel
private theorem dual_tetra_467_36 : block (tetraOk dualG dualC dualD face) 467 36 = true := by decide +kernel
private theorem dual_tetra_431_72 : block (tetraOk dualG dualC dualD face) 431 72 = true :=
  block_join (lo := 431) (a := 36) (b := 36) dual_tetra_431_36 dual_tetra_467_36
private theorem dual_tetra_503_36 : block (tetraOk dualG dualC dualD face) 503 36 = true := by decide +kernel
private theorem dual_tetra_539_36 : block (tetraOk dualG dualC dualD face) 539 36 = true := by decide +kernel
private theorem dual_tetra_503_72 : block (tetraOk dualG dualC dualD face) 503 72 = true :=
  block_join (lo := 503) (a := 36) (b := 36) dual_tetra_503_36 dual_tetra_539_36
private theorem dual_tetra_431_144 : block (tetraOk dualG dualC dualD face) 431 144 = true :=
  block_join (lo := 431) (a := 72) (b := 72) dual_tetra_431_72 dual_tetra_503_72
private theorem dual_tetra_287_288 : block (tetraOk dualG dualC dualD face) 287 288 = true :=
  block_join (lo := 287) (a := 144) (b := 144) dual_tetra_287_144 dual_tetra_431_144
private theorem dual_tetra_0_575 : block (tetraOk dualG dualC dualD face) 0 575 = true :=
  block_join (lo := 0) (a := 287) (b := 288) dual_tetra_0_287 dual_tetra_287_288
private theorem dual_tetra_575_36 : block (tetraOk dualG dualC dualD face) 575 36 = true := by decide +kernel
private theorem dual_tetra_611_36 : block (tetraOk dualG dualC dualD face) 611 36 = true := by decide +kernel
private theorem dual_tetra_575_72 : block (tetraOk dualG dualC dualD face) 575 72 = true :=
  block_join (lo := 575) (a := 36) (b := 36) dual_tetra_575_36 dual_tetra_611_36
private theorem dual_tetra_647_36 : block (tetraOk dualG dualC dualD face) 647 36 = true := by decide +kernel
private theorem dual_tetra_683_36 : block (tetraOk dualG dualC dualD face) 683 36 = true := by decide +kernel
private theorem dual_tetra_647_72 : block (tetraOk dualG dualC dualD face) 647 72 = true :=
  block_join (lo := 647) (a := 36) (b := 36) dual_tetra_647_36 dual_tetra_683_36
private theorem dual_tetra_575_144 : block (tetraOk dualG dualC dualD face) 575 144 = true :=
  block_join (lo := 575) (a := 72) (b := 72) dual_tetra_575_72 dual_tetra_647_72
private theorem dual_tetra_719_36 : block (tetraOk dualG dualC dualD face) 719 36 = true := by decide +kernel
private theorem dual_tetra_755_36 : block (tetraOk dualG dualC dualD face) 755 36 = true := by decide +kernel
private theorem dual_tetra_719_72 : block (tetraOk dualG dualC dualD face) 719 72 = true :=
  block_join (lo := 719) (a := 36) (b := 36) dual_tetra_719_36 dual_tetra_755_36
private theorem dual_tetra_791_36 : block (tetraOk dualG dualC dualD face) 791 36 = true := by decide +kernel
private theorem dual_tetra_827_36 : block (tetraOk dualG dualC dualD face) 827 36 = true := by decide +kernel
private theorem dual_tetra_791_72 : block (tetraOk dualG dualC dualD face) 791 72 = true :=
  block_join (lo := 791) (a := 36) (b := 36) dual_tetra_791_36 dual_tetra_827_36
private theorem dual_tetra_719_144 : block (tetraOk dualG dualC dualD face) 719 144 = true :=
  block_join (lo := 719) (a := 72) (b := 72) dual_tetra_719_72 dual_tetra_791_72
private theorem dual_tetra_575_288 : block (tetraOk dualG dualC dualD face) 575 288 = true :=
  block_join (lo := 575) (a := 144) (b := 144) dual_tetra_575_144 dual_tetra_719_144
private theorem dual_tetra_863_36 : block (tetraOk dualG dualC dualD face) 863 36 = true := by decide +kernel
private theorem dual_tetra_899_36 : block (tetraOk dualG dualC dualD face) 899 36 = true := by decide +kernel
private theorem dual_tetra_863_72 : block (tetraOk dualG dualC dualD face) 863 72 = true :=
  block_join (lo := 863) (a := 36) (b := 36) dual_tetra_863_36 dual_tetra_899_36
private theorem dual_tetra_935_36 : block (tetraOk dualG dualC dualD face) 935 36 = true := by decide +kernel
private theorem dual_tetra_971_36 : block (tetraOk dualG dualC dualD face) 971 36 = true := by decide +kernel
private theorem dual_tetra_935_72 : block (tetraOk dualG dualC dualD face) 935 72 = true :=
  block_join (lo := 935) (a := 36) (b := 36) dual_tetra_935_36 dual_tetra_971_36
private theorem dual_tetra_863_144 : block (tetraOk dualG dualC dualD face) 863 144 = true :=
  block_join (lo := 863) (a := 72) (b := 72) dual_tetra_863_72 dual_tetra_935_72
private theorem dual_tetra_1007_36 : block (tetraOk dualG dualC dualD face) 1007 36 = true := by decide +kernel
private theorem dual_tetra_1043_36 : block (tetraOk dualG dualC dualD face) 1043 36 = true := by decide +kernel
private theorem dual_tetra_1007_72 : block (tetraOk dualG dualC dualD face) 1007 72 = true :=
  block_join (lo := 1007) (a := 36) (b := 36) dual_tetra_1007_36 dual_tetra_1043_36
private theorem dual_tetra_1079_36 : block (tetraOk dualG dualC dualD face) 1079 36 = true := by decide +kernel
private theorem dual_tetra_1115_36 : block (tetraOk dualG dualC dualD face) 1115 36 = true := by decide +kernel
private theorem dual_tetra_1079_72 : block (tetraOk dualG dualC dualD face) 1079 72 = true :=
  block_join (lo := 1079) (a := 36) (b := 36) dual_tetra_1079_36 dual_tetra_1115_36
private theorem dual_tetra_1007_144 : block (tetraOk dualG dualC dualD face) 1007 144 = true :=
  block_join (lo := 1007) (a := 72) (b := 72) dual_tetra_1007_72 dual_tetra_1079_72
private theorem dual_tetra_863_288 : block (tetraOk dualG dualC dualD face) 863 288 = true :=
  block_join (lo := 863) (a := 144) (b := 144) dual_tetra_863_144 dual_tetra_1007_144
private theorem dual_tetra_575_576 : block (tetraOk dualG dualC dualD face) 575 576 = true :=
  block_join (lo := 575) (a := 288) (b := 288) dual_tetra_575_288 dual_tetra_863_288
private theorem dual_tetra_0_1151 : block (tetraOk dualG dualC dualD face) 0 1151 = true :=
  block_join (lo := 0) (a := 575) (b := 576) dual_tetra_0_575 dual_tetra_575_576
private theorem dual_tetra_1151_36 : block (tetraOk dualG dualC dualD face) 1151 36 = true := by decide +kernel
private theorem dual_tetra_1187_36 : block (tetraOk dualG dualC dualD face) 1187 36 = true := by decide +kernel
private theorem dual_tetra_1151_72 : block (tetraOk dualG dualC dualD face) 1151 72 = true :=
  block_join (lo := 1151) (a := 36) (b := 36) dual_tetra_1151_36 dual_tetra_1187_36
private theorem dual_tetra_1223_36 : block (tetraOk dualG dualC dualD face) 1223 36 = true := by decide +kernel
private theorem dual_tetra_1259_36 : block (tetraOk dualG dualC dualD face) 1259 36 = true := by decide +kernel
private theorem dual_tetra_1223_72 : block (tetraOk dualG dualC dualD face) 1223 72 = true :=
  block_join (lo := 1223) (a := 36) (b := 36) dual_tetra_1223_36 dual_tetra_1259_36
private theorem dual_tetra_1151_144 : block (tetraOk dualG dualC dualD face) 1151 144 = true :=
  block_join (lo := 1151) (a := 72) (b := 72) dual_tetra_1151_72 dual_tetra_1223_72
private theorem dual_tetra_1295_36 : block (tetraOk dualG dualC dualD face) 1295 36 = true := by decide +kernel
private theorem dual_tetra_1331_36 : block (tetraOk dualG dualC dualD face) 1331 36 = true := by decide +kernel
private theorem dual_tetra_1295_72 : block (tetraOk dualG dualC dualD face) 1295 72 = true :=
  block_join (lo := 1295) (a := 36) (b := 36) dual_tetra_1295_36 dual_tetra_1331_36
private theorem dual_tetra_1367_36 : block (tetraOk dualG dualC dualD face) 1367 36 = true := by decide +kernel
private theorem dual_tetra_1403_36 : block (tetraOk dualG dualC dualD face) 1403 36 = true := by decide +kernel
private theorem dual_tetra_1367_72 : block (tetraOk dualG dualC dualD face) 1367 72 = true :=
  block_join (lo := 1367) (a := 36) (b := 36) dual_tetra_1367_36 dual_tetra_1403_36
private theorem dual_tetra_1295_144 : block (tetraOk dualG dualC dualD face) 1295 144 = true :=
  block_join (lo := 1295) (a := 72) (b := 72) dual_tetra_1295_72 dual_tetra_1367_72
private theorem dual_tetra_1151_288 : block (tetraOk dualG dualC dualD face) 1151 288 = true :=
  block_join (lo := 1151) (a := 144) (b := 144) dual_tetra_1151_144 dual_tetra_1295_144
private theorem dual_tetra_1439_36 : block (tetraOk dualG dualC dualD face) 1439 36 = true := by decide +kernel
private theorem dual_tetra_1475_36 : block (tetraOk dualG dualC dualD face) 1475 36 = true := by decide +kernel
private theorem dual_tetra_1439_72 : block (tetraOk dualG dualC dualD face) 1439 72 = true :=
  block_join (lo := 1439) (a := 36) (b := 36) dual_tetra_1439_36 dual_tetra_1475_36
private theorem dual_tetra_1511_36 : block (tetraOk dualG dualC dualD face) 1511 36 = true := by decide +kernel
private theorem dual_tetra_1547_36 : block (tetraOk dualG dualC dualD face) 1547 36 = true := by decide +kernel
private theorem dual_tetra_1511_72 : block (tetraOk dualG dualC dualD face) 1511 72 = true :=
  block_join (lo := 1511) (a := 36) (b := 36) dual_tetra_1511_36 dual_tetra_1547_36
private theorem dual_tetra_1439_144 : block (tetraOk dualG dualC dualD face) 1439 144 = true :=
  block_join (lo := 1439) (a := 72) (b := 72) dual_tetra_1439_72 dual_tetra_1511_72
private theorem dual_tetra_1583_36 : block (tetraOk dualG dualC dualD face) 1583 36 = true := by decide +kernel
private theorem dual_tetra_1619_36 : block (tetraOk dualG dualC dualD face) 1619 36 = true := by decide +kernel
private theorem dual_tetra_1583_72 : block (tetraOk dualG dualC dualD face) 1583 72 = true :=
  block_join (lo := 1583) (a := 36) (b := 36) dual_tetra_1583_36 dual_tetra_1619_36
private theorem dual_tetra_1655_36 : block (tetraOk dualG dualC dualD face) 1655 36 = true := by decide +kernel
private theorem dual_tetra_1691_36 : block (tetraOk dualG dualC dualD face) 1691 36 = true := by decide +kernel
private theorem dual_tetra_1655_72 : block (tetraOk dualG dualC dualD face) 1655 72 = true :=
  block_join (lo := 1655) (a := 36) (b := 36) dual_tetra_1655_36 dual_tetra_1691_36
private theorem dual_tetra_1583_144 : block (tetraOk dualG dualC dualD face) 1583 144 = true :=
  block_join (lo := 1583) (a := 72) (b := 72) dual_tetra_1583_72 dual_tetra_1655_72
private theorem dual_tetra_1439_288 : block (tetraOk dualG dualC dualD face) 1439 288 = true :=
  block_join (lo := 1439) (a := 144) (b := 144) dual_tetra_1439_144 dual_tetra_1583_144
private theorem dual_tetra_1151_576 : block (tetraOk dualG dualC dualD face) 1151 576 = true :=
  block_join (lo := 1151) (a := 288) (b := 288) dual_tetra_1151_288 dual_tetra_1439_288
private theorem dual_tetra_1727_36 : block (tetraOk dualG dualC dualD face) 1727 36 = true := by decide +kernel
private theorem dual_tetra_1763_36 : block (tetraOk dualG dualC dualD face) 1763 36 = true := by decide +kernel
private theorem dual_tetra_1727_72 : block (tetraOk dualG dualC dualD face) 1727 72 = true :=
  block_join (lo := 1727) (a := 36) (b := 36) dual_tetra_1727_36 dual_tetra_1763_36
private theorem dual_tetra_1799_36 : block (tetraOk dualG dualC dualD face) 1799 36 = true := by decide +kernel
private theorem dual_tetra_1835_36 : block (tetraOk dualG dualC dualD face) 1835 36 = true := by decide +kernel
private theorem dual_tetra_1799_72 : block (tetraOk dualG dualC dualD face) 1799 72 = true :=
  block_join (lo := 1799) (a := 36) (b := 36) dual_tetra_1799_36 dual_tetra_1835_36
private theorem dual_tetra_1727_144 : block (tetraOk dualG dualC dualD face) 1727 144 = true :=
  block_join (lo := 1727) (a := 72) (b := 72) dual_tetra_1727_72 dual_tetra_1799_72
private theorem dual_tetra_1871_36 : block (tetraOk dualG dualC dualD face) 1871 36 = true := by decide +kernel
private theorem dual_tetra_1907_36 : block (tetraOk dualG dualC dualD face) 1907 36 = true := by decide +kernel
private theorem dual_tetra_1871_72 : block (tetraOk dualG dualC dualD face) 1871 72 = true :=
  block_join (lo := 1871) (a := 36) (b := 36) dual_tetra_1871_36 dual_tetra_1907_36
private theorem dual_tetra_1943_36 : block (tetraOk dualG dualC dualD face) 1943 36 = true := by decide +kernel
private theorem dual_tetra_1979_36 : block (tetraOk dualG dualC dualD face) 1979 36 = true := by decide +kernel
private theorem dual_tetra_1943_72 : block (tetraOk dualG dualC dualD face) 1943 72 = true :=
  block_join (lo := 1943) (a := 36) (b := 36) dual_tetra_1943_36 dual_tetra_1979_36
private theorem dual_tetra_1871_144 : block (tetraOk dualG dualC dualD face) 1871 144 = true :=
  block_join (lo := 1871) (a := 72) (b := 72) dual_tetra_1871_72 dual_tetra_1943_72
private theorem dual_tetra_1727_288 : block (tetraOk dualG dualC dualD face) 1727 288 = true :=
  block_join (lo := 1727) (a := 144) (b := 144) dual_tetra_1727_144 dual_tetra_1871_144
private theorem dual_tetra_2015_36 : block (tetraOk dualG dualC dualD face) 2015 36 = true := by decide +kernel
private theorem dual_tetra_2051_36 : block (tetraOk dualG dualC dualD face) 2051 36 = true := by decide +kernel
private theorem dual_tetra_2015_72 : block (tetraOk dualG dualC dualD face) 2015 72 = true :=
  block_join (lo := 2015) (a := 36) (b := 36) dual_tetra_2015_36 dual_tetra_2051_36
private theorem dual_tetra_2087_36 : block (tetraOk dualG dualC dualD face) 2087 36 = true := by decide +kernel
private theorem dual_tetra_2123_36 : block (tetraOk dualG dualC dualD face) 2123 36 = true := by decide +kernel
private theorem dual_tetra_2087_72 : block (tetraOk dualG dualC dualD face) 2087 72 = true :=
  block_join (lo := 2087) (a := 36) (b := 36) dual_tetra_2087_36 dual_tetra_2123_36
private theorem dual_tetra_2015_144 : block (tetraOk dualG dualC dualD face) 2015 144 = true :=
  block_join (lo := 2015) (a := 72) (b := 72) dual_tetra_2015_72 dual_tetra_2087_72
private theorem dual_tetra_2159_36 : block (tetraOk dualG dualC dualD face) 2159 36 = true := by decide +kernel
private theorem dual_tetra_2195_36 : block (tetraOk dualG dualC dualD face) 2195 36 = true := by decide +kernel
private theorem dual_tetra_2159_72 : block (tetraOk dualG dualC dualD face) 2159 72 = true :=
  block_join (lo := 2159) (a := 36) (b := 36) dual_tetra_2159_36 dual_tetra_2195_36
private theorem dual_tetra_2231_36 : block (tetraOk dualG dualC dualD face) 2231 36 = true := by decide +kernel
private theorem dual_tetra_2267_36 : block (tetraOk dualG dualC dualD face) 2267 36 = true := by decide +kernel
private theorem dual_tetra_2231_72 : block (tetraOk dualG dualC dualD face) 2231 72 = true :=
  block_join (lo := 2231) (a := 36) (b := 36) dual_tetra_2231_36 dual_tetra_2267_36
private theorem dual_tetra_2159_144 : block (tetraOk dualG dualC dualD face) 2159 144 = true :=
  block_join (lo := 2159) (a := 72) (b := 72) dual_tetra_2159_72 dual_tetra_2231_72
private theorem dual_tetra_2015_288 : block (tetraOk dualG dualC dualD face) 2015 288 = true :=
  block_join (lo := 2015) (a := 144) (b := 144) dual_tetra_2015_144 dual_tetra_2159_144
private theorem dual_tetra_1727_576 : block (tetraOk dualG dualC dualD face) 1727 576 = true :=
  block_join (lo := 1727) (a := 288) (b := 288) dual_tetra_1727_288 dual_tetra_2015_288
private theorem dual_tetra_1151_1152 : block (tetraOk dualG dualC dualD face) 1151 1152 = true :=
  block_join (lo := 1151) (a := 576) (b := 576) dual_tetra_1151_576 dual_tetra_1727_576
private theorem dual_tetra_0_2303 : block (tetraOk dualG dualC dualD face) 0 2303 = true :=
  block_join (lo := 0) (a := 1151) (b := 1152) dual_tetra_0_1151 dual_tetra_1151_1152
private theorem dual_tetra_2303_36 : block (tetraOk dualG dualC dualD face) 2303 36 = true := by decide +kernel
private theorem dual_tetra_2339_36 : block (tetraOk dualG dualC dualD face) 2339 36 = true := by decide +kernel
private theorem dual_tetra_2303_72 : block (tetraOk dualG dualC dualD face) 2303 72 = true :=
  block_join (lo := 2303) (a := 36) (b := 36) dual_tetra_2303_36 dual_tetra_2339_36
private theorem dual_tetra_2375_36 : block (tetraOk dualG dualC dualD face) 2375 36 = true := by decide +kernel
private theorem dual_tetra_2411_36 : block (tetraOk dualG dualC dualD face) 2411 36 = true := by decide +kernel
private theorem dual_tetra_2375_72 : block (tetraOk dualG dualC dualD face) 2375 72 = true :=
  block_join (lo := 2375) (a := 36) (b := 36) dual_tetra_2375_36 dual_tetra_2411_36
private theorem dual_tetra_2303_144 : block (tetraOk dualG dualC dualD face) 2303 144 = true :=
  block_join (lo := 2303) (a := 72) (b := 72) dual_tetra_2303_72 dual_tetra_2375_72
private theorem dual_tetra_2447_36 : block (tetraOk dualG dualC dualD face) 2447 36 = true := by decide +kernel
private theorem dual_tetra_2483_36 : block (tetraOk dualG dualC dualD face) 2483 36 = true := by decide +kernel
private theorem dual_tetra_2447_72 : block (tetraOk dualG dualC dualD face) 2447 72 = true :=
  block_join (lo := 2447) (a := 36) (b := 36) dual_tetra_2447_36 dual_tetra_2483_36
private theorem dual_tetra_2519_36 : block (tetraOk dualG dualC dualD face) 2519 36 = true := by decide +kernel
private theorem dual_tetra_2555_36 : block (tetraOk dualG dualC dualD face) 2555 36 = true := by decide +kernel
private theorem dual_tetra_2519_72 : block (tetraOk dualG dualC dualD face) 2519 72 = true :=
  block_join (lo := 2519) (a := 36) (b := 36) dual_tetra_2519_36 dual_tetra_2555_36
private theorem dual_tetra_2447_144 : block (tetraOk dualG dualC dualD face) 2447 144 = true :=
  block_join (lo := 2447) (a := 72) (b := 72) dual_tetra_2447_72 dual_tetra_2519_72
private theorem dual_tetra_2303_288 : block (tetraOk dualG dualC dualD face) 2303 288 = true :=
  block_join (lo := 2303) (a := 144) (b := 144) dual_tetra_2303_144 dual_tetra_2447_144
private theorem dual_tetra_2591_36 : block (tetraOk dualG dualC dualD face) 2591 36 = true := by decide +kernel
private theorem dual_tetra_2627_36 : block (tetraOk dualG dualC dualD face) 2627 36 = true := by decide +kernel
private theorem dual_tetra_2591_72 : block (tetraOk dualG dualC dualD face) 2591 72 = true :=
  block_join (lo := 2591) (a := 36) (b := 36) dual_tetra_2591_36 dual_tetra_2627_36
private theorem dual_tetra_2663_36 : block (tetraOk dualG dualC dualD face) 2663 36 = true := by decide +kernel
private theorem dual_tetra_2699_36 : block (tetraOk dualG dualC dualD face) 2699 36 = true := by decide +kernel
private theorem dual_tetra_2663_72 : block (tetraOk dualG dualC dualD face) 2663 72 = true :=
  block_join (lo := 2663) (a := 36) (b := 36) dual_tetra_2663_36 dual_tetra_2699_36
private theorem dual_tetra_2591_144 : block (tetraOk dualG dualC dualD face) 2591 144 = true :=
  block_join (lo := 2591) (a := 72) (b := 72) dual_tetra_2591_72 dual_tetra_2663_72
private theorem dual_tetra_2735_36 : block (tetraOk dualG dualC dualD face) 2735 36 = true := by decide +kernel
private theorem dual_tetra_2771_36 : block (tetraOk dualG dualC dualD face) 2771 36 = true := by decide +kernel
private theorem dual_tetra_2735_72 : block (tetraOk dualG dualC dualD face) 2735 72 = true :=
  block_join (lo := 2735) (a := 36) (b := 36) dual_tetra_2735_36 dual_tetra_2771_36
private theorem dual_tetra_2807_36 : block (tetraOk dualG dualC dualD face) 2807 36 = true := by decide +kernel
private theorem dual_tetra_2843_36 : block (tetraOk dualG dualC dualD face) 2843 36 = true := by decide +kernel
private theorem dual_tetra_2807_72 : block (tetraOk dualG dualC dualD face) 2807 72 = true :=
  block_join (lo := 2807) (a := 36) (b := 36) dual_tetra_2807_36 dual_tetra_2843_36
private theorem dual_tetra_2735_144 : block (tetraOk dualG dualC dualD face) 2735 144 = true :=
  block_join (lo := 2735) (a := 72) (b := 72) dual_tetra_2735_72 dual_tetra_2807_72
private theorem dual_tetra_2591_288 : block (tetraOk dualG dualC dualD face) 2591 288 = true :=
  block_join (lo := 2591) (a := 144) (b := 144) dual_tetra_2591_144 dual_tetra_2735_144
private theorem dual_tetra_2303_576 : block (tetraOk dualG dualC dualD face) 2303 576 = true :=
  block_join (lo := 2303) (a := 288) (b := 288) dual_tetra_2303_288 dual_tetra_2591_288
private theorem dual_tetra_2879_36 : block (tetraOk dualG dualC dualD face) 2879 36 = true := by decide +kernel
private theorem dual_tetra_2915_36 : block (tetraOk dualG dualC dualD face) 2915 36 = true := by decide +kernel
private theorem dual_tetra_2879_72 : block (tetraOk dualG dualC dualD face) 2879 72 = true :=
  block_join (lo := 2879) (a := 36) (b := 36) dual_tetra_2879_36 dual_tetra_2915_36
private theorem dual_tetra_2951_36 : block (tetraOk dualG dualC dualD face) 2951 36 = true := by decide +kernel
private theorem dual_tetra_2987_36 : block (tetraOk dualG dualC dualD face) 2987 36 = true := by decide +kernel
private theorem dual_tetra_2951_72 : block (tetraOk dualG dualC dualD face) 2951 72 = true :=
  block_join (lo := 2951) (a := 36) (b := 36) dual_tetra_2951_36 dual_tetra_2987_36
private theorem dual_tetra_2879_144 : block (tetraOk dualG dualC dualD face) 2879 144 = true :=
  block_join (lo := 2879) (a := 72) (b := 72) dual_tetra_2879_72 dual_tetra_2951_72
private theorem dual_tetra_3023_36 : block (tetraOk dualG dualC dualD face) 3023 36 = true := by decide +kernel
private theorem dual_tetra_3059_36 : block (tetraOk dualG dualC dualD face) 3059 36 = true := by decide +kernel
private theorem dual_tetra_3023_72 : block (tetraOk dualG dualC dualD face) 3023 72 = true :=
  block_join (lo := 3023) (a := 36) (b := 36) dual_tetra_3023_36 dual_tetra_3059_36
private theorem dual_tetra_3095_36 : block (tetraOk dualG dualC dualD face) 3095 36 = true := by decide +kernel
private theorem dual_tetra_3131_36 : block (tetraOk dualG dualC dualD face) 3131 36 = true := by decide +kernel
private theorem dual_tetra_3095_72 : block (tetraOk dualG dualC dualD face) 3095 72 = true :=
  block_join (lo := 3095) (a := 36) (b := 36) dual_tetra_3095_36 dual_tetra_3131_36
private theorem dual_tetra_3023_144 : block (tetraOk dualG dualC dualD face) 3023 144 = true :=
  block_join (lo := 3023) (a := 72) (b := 72) dual_tetra_3023_72 dual_tetra_3095_72
private theorem dual_tetra_2879_288 : block (tetraOk dualG dualC dualD face) 2879 288 = true :=
  block_join (lo := 2879) (a := 144) (b := 144) dual_tetra_2879_144 dual_tetra_3023_144
private theorem dual_tetra_3167_36 : block (tetraOk dualG dualC dualD face) 3167 36 = true := by decide +kernel
private theorem dual_tetra_3203_36 : block (tetraOk dualG dualC dualD face) 3203 36 = true := by decide +kernel
private theorem dual_tetra_3167_72 : block (tetraOk dualG dualC dualD face) 3167 72 = true :=
  block_join (lo := 3167) (a := 36) (b := 36) dual_tetra_3167_36 dual_tetra_3203_36
private theorem dual_tetra_3239_36 : block (tetraOk dualG dualC dualD face) 3239 36 = true := by decide +kernel
private theorem dual_tetra_3275_36 : block (tetraOk dualG dualC dualD face) 3275 36 = true := by decide +kernel
private theorem dual_tetra_3239_72 : block (tetraOk dualG dualC dualD face) 3239 72 = true :=
  block_join (lo := 3239) (a := 36) (b := 36) dual_tetra_3239_36 dual_tetra_3275_36
private theorem dual_tetra_3167_144 : block (tetraOk dualG dualC dualD face) 3167 144 = true :=
  block_join (lo := 3167) (a := 72) (b := 72) dual_tetra_3167_72 dual_tetra_3239_72
private theorem dual_tetra_3311_36 : block (tetraOk dualG dualC dualD face) 3311 36 = true := by decide +kernel
private theorem dual_tetra_3347_36 : block (tetraOk dualG dualC dualD face) 3347 36 = true := by decide +kernel
private theorem dual_tetra_3311_72 : block (tetraOk dualG dualC dualD face) 3311 72 = true :=
  block_join (lo := 3311) (a := 36) (b := 36) dual_tetra_3311_36 dual_tetra_3347_36
private theorem dual_tetra_3383_36 : block (tetraOk dualG dualC dualD face) 3383 36 = true := by decide +kernel
private theorem dual_tetra_3419_36 : block (tetraOk dualG dualC dualD face) 3419 36 = true := by decide +kernel
private theorem dual_tetra_3383_72 : block (tetraOk dualG dualC dualD face) 3383 72 = true :=
  block_join (lo := 3383) (a := 36) (b := 36) dual_tetra_3383_36 dual_tetra_3419_36
private theorem dual_tetra_3311_144 : block (tetraOk dualG dualC dualD face) 3311 144 = true :=
  block_join (lo := 3311) (a := 72) (b := 72) dual_tetra_3311_72 dual_tetra_3383_72
private theorem dual_tetra_3167_288 : block (tetraOk dualG dualC dualD face) 3167 288 = true :=
  block_join (lo := 3167) (a := 144) (b := 144) dual_tetra_3167_144 dual_tetra_3311_144
private theorem dual_tetra_2879_576 : block (tetraOk dualG dualC dualD face) 2879 576 = true :=
  block_join (lo := 2879) (a := 288) (b := 288) dual_tetra_2879_288 dual_tetra_3167_288
private theorem dual_tetra_2303_1152 : block (tetraOk dualG dualC dualD face) 2303 1152 = true :=
  block_join (lo := 2303) (a := 576) (b := 576) dual_tetra_2303_576 dual_tetra_2879_576
private theorem dual_tetra_3455_36 : block (tetraOk dualG dualC dualD face) 3455 36 = true := by decide +kernel
private theorem dual_tetra_3491_36 : block (tetraOk dualG dualC dualD face) 3491 36 = true := by decide +kernel
private theorem dual_tetra_3455_72 : block (tetraOk dualG dualC dualD face) 3455 72 = true :=
  block_join (lo := 3455) (a := 36) (b := 36) dual_tetra_3455_36 dual_tetra_3491_36
private theorem dual_tetra_3527_36 : block (tetraOk dualG dualC dualD face) 3527 36 = true := by decide +kernel
private theorem dual_tetra_3563_36 : block (tetraOk dualG dualC dualD face) 3563 36 = true := by decide +kernel
private theorem dual_tetra_3527_72 : block (tetraOk dualG dualC dualD face) 3527 72 = true :=
  block_join (lo := 3527) (a := 36) (b := 36) dual_tetra_3527_36 dual_tetra_3563_36
private theorem dual_tetra_3455_144 : block (tetraOk dualG dualC dualD face) 3455 144 = true :=
  block_join (lo := 3455) (a := 72) (b := 72) dual_tetra_3455_72 dual_tetra_3527_72
private theorem dual_tetra_3599_36 : block (tetraOk dualG dualC dualD face) 3599 36 = true := by decide +kernel
private theorem dual_tetra_3635_36 : block (tetraOk dualG dualC dualD face) 3635 36 = true := by decide +kernel
private theorem dual_tetra_3599_72 : block (tetraOk dualG dualC dualD face) 3599 72 = true :=
  block_join (lo := 3599) (a := 36) (b := 36) dual_tetra_3599_36 dual_tetra_3635_36
private theorem dual_tetra_3671_36 : block (tetraOk dualG dualC dualD face) 3671 36 = true := by decide +kernel
private theorem dual_tetra_3707_36 : block (tetraOk dualG dualC dualD face) 3707 36 = true := by decide +kernel
private theorem dual_tetra_3671_72 : block (tetraOk dualG dualC dualD face) 3671 72 = true :=
  block_join (lo := 3671) (a := 36) (b := 36) dual_tetra_3671_36 dual_tetra_3707_36
private theorem dual_tetra_3599_144 : block (tetraOk dualG dualC dualD face) 3599 144 = true :=
  block_join (lo := 3599) (a := 72) (b := 72) dual_tetra_3599_72 dual_tetra_3671_72
private theorem dual_tetra_3455_288 : block (tetraOk dualG dualC dualD face) 3455 288 = true :=
  block_join (lo := 3455) (a := 144) (b := 144) dual_tetra_3455_144 dual_tetra_3599_144
private theorem dual_tetra_3743_36 : block (tetraOk dualG dualC dualD face) 3743 36 = true := by decide +kernel
private theorem dual_tetra_3779_36 : block (tetraOk dualG dualC dualD face) 3779 36 = true := by decide +kernel
private theorem dual_tetra_3743_72 : block (tetraOk dualG dualC dualD face) 3743 72 = true :=
  block_join (lo := 3743) (a := 36) (b := 36) dual_tetra_3743_36 dual_tetra_3779_36
private theorem dual_tetra_3815_36 : block (tetraOk dualG dualC dualD face) 3815 36 = true := by decide +kernel
private theorem dual_tetra_3851_36 : block (tetraOk dualG dualC dualD face) 3851 36 = true := by decide +kernel
private theorem dual_tetra_3815_72 : block (tetraOk dualG dualC dualD face) 3815 72 = true :=
  block_join (lo := 3815) (a := 36) (b := 36) dual_tetra_3815_36 dual_tetra_3851_36
private theorem dual_tetra_3743_144 : block (tetraOk dualG dualC dualD face) 3743 144 = true :=
  block_join (lo := 3743) (a := 72) (b := 72) dual_tetra_3743_72 dual_tetra_3815_72
private theorem dual_tetra_3887_36 : block (tetraOk dualG dualC dualD face) 3887 36 = true := by decide +kernel
private theorem dual_tetra_3923_36 : block (tetraOk dualG dualC dualD face) 3923 36 = true := by decide +kernel
private theorem dual_tetra_3887_72 : block (tetraOk dualG dualC dualD face) 3887 72 = true :=
  block_join (lo := 3887) (a := 36) (b := 36) dual_tetra_3887_36 dual_tetra_3923_36
private theorem dual_tetra_3959_36 : block (tetraOk dualG dualC dualD face) 3959 36 = true := by decide +kernel
private theorem dual_tetra_3995_36 : block (tetraOk dualG dualC dualD face) 3995 36 = true := by decide +kernel
private theorem dual_tetra_3959_72 : block (tetraOk dualG dualC dualD face) 3959 72 = true :=
  block_join (lo := 3959) (a := 36) (b := 36) dual_tetra_3959_36 dual_tetra_3995_36
private theorem dual_tetra_3887_144 : block (tetraOk dualG dualC dualD face) 3887 144 = true :=
  block_join (lo := 3887) (a := 72) (b := 72) dual_tetra_3887_72 dual_tetra_3959_72
private theorem dual_tetra_3743_288 : block (tetraOk dualG dualC dualD face) 3743 288 = true :=
  block_join (lo := 3743) (a := 144) (b := 144) dual_tetra_3743_144 dual_tetra_3887_144
private theorem dual_tetra_3455_576 : block (tetraOk dualG dualC dualD face) 3455 576 = true :=
  block_join (lo := 3455) (a := 288) (b := 288) dual_tetra_3455_288 dual_tetra_3743_288
private theorem dual_tetra_4031_36 : block (tetraOk dualG dualC dualD face) 4031 36 = true := by decide +kernel
private theorem dual_tetra_4067_36 : block (tetraOk dualG dualC dualD face) 4067 36 = true := by decide +kernel
private theorem dual_tetra_4031_72 : block (tetraOk dualG dualC dualD face) 4031 72 = true :=
  block_join (lo := 4031) (a := 36) (b := 36) dual_tetra_4031_36 dual_tetra_4067_36
private theorem dual_tetra_4103_36 : block (tetraOk dualG dualC dualD face) 4103 36 = true := by decide +kernel
private theorem dual_tetra_4139_36 : block (tetraOk dualG dualC dualD face) 4139 36 = true := by decide +kernel
private theorem dual_tetra_4103_72 : block (tetraOk dualG dualC dualD face) 4103 72 = true :=
  block_join (lo := 4103) (a := 36) (b := 36) dual_tetra_4103_36 dual_tetra_4139_36
private theorem dual_tetra_4031_144 : block (tetraOk dualG dualC dualD face) 4031 144 = true :=
  block_join (lo := 4031) (a := 72) (b := 72) dual_tetra_4031_72 dual_tetra_4103_72
private theorem dual_tetra_4175_36 : block (tetraOk dualG dualC dualD face) 4175 36 = true := by decide +kernel
private theorem dual_tetra_4211_36 : block (tetraOk dualG dualC dualD face) 4211 36 = true := by decide +kernel
private theorem dual_tetra_4175_72 : block (tetraOk dualG dualC dualD face) 4175 72 = true :=
  block_join (lo := 4175) (a := 36) (b := 36) dual_tetra_4175_36 dual_tetra_4211_36
private theorem dual_tetra_4247_36 : block (tetraOk dualG dualC dualD face) 4247 36 = true := by decide +kernel
private theorem dual_tetra_4283_36 : block (tetraOk dualG dualC dualD face) 4283 36 = true := by decide +kernel
private theorem dual_tetra_4247_72 : block (tetraOk dualG dualC dualD face) 4247 72 = true :=
  block_join (lo := 4247) (a := 36) (b := 36) dual_tetra_4247_36 dual_tetra_4283_36
private theorem dual_tetra_4175_144 : block (tetraOk dualG dualC dualD face) 4175 144 = true :=
  block_join (lo := 4175) (a := 72) (b := 72) dual_tetra_4175_72 dual_tetra_4247_72
private theorem dual_tetra_4031_288 : block (tetraOk dualG dualC dualD face) 4031 288 = true :=
  block_join (lo := 4031) (a := 144) (b := 144) dual_tetra_4031_144 dual_tetra_4175_144
private theorem dual_tetra_4319_36 : block (tetraOk dualG dualC dualD face) 4319 36 = true := by decide +kernel
private theorem dual_tetra_4355_36 : block (tetraOk dualG dualC dualD face) 4355 36 = true := by decide +kernel
private theorem dual_tetra_4319_72 : block (tetraOk dualG dualC dualD face) 4319 72 = true :=
  block_join (lo := 4319) (a := 36) (b := 36) dual_tetra_4319_36 dual_tetra_4355_36
private theorem dual_tetra_4391_36 : block (tetraOk dualG dualC dualD face) 4391 36 = true := by decide +kernel
private theorem dual_tetra_4427_36 : block (tetraOk dualG dualC dualD face) 4427 36 = true := by decide +kernel
private theorem dual_tetra_4391_72 : block (tetraOk dualG dualC dualD face) 4391 72 = true :=
  block_join (lo := 4391) (a := 36) (b := 36) dual_tetra_4391_36 dual_tetra_4427_36
private theorem dual_tetra_4319_144 : block (tetraOk dualG dualC dualD face) 4319 144 = true :=
  block_join (lo := 4319) (a := 72) (b := 72) dual_tetra_4319_72 dual_tetra_4391_72
private theorem dual_tetra_4463_36 : block (tetraOk dualG dualC dualD face) 4463 36 = true := by decide +kernel
private theorem dual_tetra_4499_36 : block (tetraOk dualG dualC dualD face) 4499 36 = true := by decide +kernel
private theorem dual_tetra_4463_72 : block (tetraOk dualG dualC dualD face) 4463 72 = true :=
  block_join (lo := 4463) (a := 36) (b := 36) dual_tetra_4463_36 dual_tetra_4499_36
private theorem dual_tetra_4535_36 : block (tetraOk dualG dualC dualD face) 4535 36 = true := by decide +kernel
private theorem dual_tetra_4571_36 : block (tetraOk dualG dualC dualD face) 4571 36 = true := by decide +kernel
private theorem dual_tetra_4535_72 : block (tetraOk dualG dualC dualD face) 4535 72 = true :=
  block_join (lo := 4535) (a := 36) (b := 36) dual_tetra_4535_36 dual_tetra_4571_36
private theorem dual_tetra_4463_144 : block (tetraOk dualG dualC dualD face) 4463 144 = true :=
  block_join (lo := 4463) (a := 72) (b := 72) dual_tetra_4463_72 dual_tetra_4535_72
private theorem dual_tetra_4319_288 : block (tetraOk dualG dualC dualD face) 4319 288 = true :=
  block_join (lo := 4319) (a := 144) (b := 144) dual_tetra_4319_144 dual_tetra_4463_144
private theorem dual_tetra_4031_576 : block (tetraOk dualG dualC dualD face) 4031 576 = true :=
  block_join (lo := 4031) (a := 288) (b := 288) dual_tetra_4031_288 dual_tetra_4319_288
private theorem dual_tetra_3455_1152 : block (tetraOk dualG dualC dualD face) 3455 1152 = true :=
  block_join (lo := 3455) (a := 576) (b := 576) dual_tetra_3455_576 dual_tetra_4031_576
private theorem dual_tetra_2303_2304 : block (tetraOk dualG dualC dualD face) 2303 2304 = true :=
  block_join (lo := 2303) (a := 1152) (b := 1152) dual_tetra_2303_1152 dual_tetra_3455_1152
private theorem dual_tetra_0_4607 : block (tetraOk dualG dualC dualD face) 0 4607 = true :=
  block_join (lo := 0) (a := 2303) (b := 2304) dual_tetra_0_2303 dual_tetra_2303_2304
private theorem dual_tetra_4607_36 : block (tetraOk dualG dualC dualD face) 4607 36 = true := by decide +kernel
private theorem dual_tetra_4643_36 : block (tetraOk dualG dualC dualD face) 4643 36 = true := by decide +kernel
private theorem dual_tetra_4607_72 : block (tetraOk dualG dualC dualD face) 4607 72 = true :=
  block_join (lo := 4607) (a := 36) (b := 36) dual_tetra_4607_36 dual_tetra_4643_36
private theorem dual_tetra_4679_36 : block (tetraOk dualG dualC dualD face) 4679 36 = true := by decide +kernel
private theorem dual_tetra_4715_36 : block (tetraOk dualG dualC dualD face) 4715 36 = true := by decide +kernel
private theorem dual_tetra_4679_72 : block (tetraOk dualG dualC dualD face) 4679 72 = true :=
  block_join (lo := 4679) (a := 36) (b := 36) dual_tetra_4679_36 dual_tetra_4715_36
private theorem dual_tetra_4607_144 : block (tetraOk dualG dualC dualD face) 4607 144 = true :=
  block_join (lo := 4607) (a := 72) (b := 72) dual_tetra_4607_72 dual_tetra_4679_72
private theorem dual_tetra_4751_36 : block (tetraOk dualG dualC dualD face) 4751 36 = true := by decide +kernel
private theorem dual_tetra_4787_36 : block (tetraOk dualG dualC dualD face) 4787 36 = true := by decide +kernel
private theorem dual_tetra_4751_72 : block (tetraOk dualG dualC dualD face) 4751 72 = true :=
  block_join (lo := 4751) (a := 36) (b := 36) dual_tetra_4751_36 dual_tetra_4787_36
private theorem dual_tetra_4823_36 : block (tetraOk dualG dualC dualD face) 4823 36 = true := by decide +kernel
private theorem dual_tetra_4859_36 : block (tetraOk dualG dualC dualD face) 4859 36 = true := by decide +kernel
private theorem dual_tetra_4823_72 : block (tetraOk dualG dualC dualD face) 4823 72 = true :=
  block_join (lo := 4823) (a := 36) (b := 36) dual_tetra_4823_36 dual_tetra_4859_36
private theorem dual_tetra_4751_144 : block (tetraOk dualG dualC dualD face) 4751 144 = true :=
  block_join (lo := 4751) (a := 72) (b := 72) dual_tetra_4751_72 dual_tetra_4823_72
private theorem dual_tetra_4607_288 : block (tetraOk dualG dualC dualD face) 4607 288 = true :=
  block_join (lo := 4607) (a := 144) (b := 144) dual_tetra_4607_144 dual_tetra_4751_144
private theorem dual_tetra_4895_36 : block (tetraOk dualG dualC dualD face) 4895 36 = true := by decide +kernel
private theorem dual_tetra_4931_36 : block (tetraOk dualG dualC dualD face) 4931 36 = true := by decide +kernel
private theorem dual_tetra_4895_72 : block (tetraOk dualG dualC dualD face) 4895 72 = true :=
  block_join (lo := 4895) (a := 36) (b := 36) dual_tetra_4895_36 dual_tetra_4931_36
private theorem dual_tetra_4967_36 : block (tetraOk dualG dualC dualD face) 4967 36 = true := by decide +kernel
private theorem dual_tetra_5003_36 : block (tetraOk dualG dualC dualD face) 5003 36 = true := by decide +kernel
private theorem dual_tetra_4967_72 : block (tetraOk dualG dualC dualD face) 4967 72 = true :=
  block_join (lo := 4967) (a := 36) (b := 36) dual_tetra_4967_36 dual_tetra_5003_36
private theorem dual_tetra_4895_144 : block (tetraOk dualG dualC dualD face) 4895 144 = true :=
  block_join (lo := 4895) (a := 72) (b := 72) dual_tetra_4895_72 dual_tetra_4967_72
private theorem dual_tetra_5039_36 : block (tetraOk dualG dualC dualD face) 5039 36 = true := by decide +kernel
private theorem dual_tetra_5075_36 : block (tetraOk dualG dualC dualD face) 5075 36 = true := by decide +kernel
private theorem dual_tetra_5039_72 : block (tetraOk dualG dualC dualD face) 5039 72 = true :=
  block_join (lo := 5039) (a := 36) (b := 36) dual_tetra_5039_36 dual_tetra_5075_36
private theorem dual_tetra_5111_36 : block (tetraOk dualG dualC dualD face) 5111 36 = true := by decide +kernel
private theorem dual_tetra_5147_36 : block (tetraOk dualG dualC dualD face) 5147 36 = true := by decide +kernel
private theorem dual_tetra_5111_72 : block (tetraOk dualG dualC dualD face) 5111 72 = true :=
  block_join (lo := 5111) (a := 36) (b := 36) dual_tetra_5111_36 dual_tetra_5147_36
private theorem dual_tetra_5039_144 : block (tetraOk dualG dualC dualD face) 5039 144 = true :=
  block_join (lo := 5039) (a := 72) (b := 72) dual_tetra_5039_72 dual_tetra_5111_72
private theorem dual_tetra_4895_288 : block (tetraOk dualG dualC dualD face) 4895 288 = true :=
  block_join (lo := 4895) (a := 144) (b := 144) dual_tetra_4895_144 dual_tetra_5039_144
private theorem dual_tetra_4607_576 : block (tetraOk dualG dualC dualD face) 4607 576 = true :=
  block_join (lo := 4607) (a := 288) (b := 288) dual_tetra_4607_288 dual_tetra_4895_288
private theorem dual_tetra_5183_36 : block (tetraOk dualG dualC dualD face) 5183 36 = true := by decide +kernel
private theorem dual_tetra_5219_36 : block (tetraOk dualG dualC dualD face) 5219 36 = true := by decide +kernel
private theorem dual_tetra_5183_72 : block (tetraOk dualG dualC dualD face) 5183 72 = true :=
  block_join (lo := 5183) (a := 36) (b := 36) dual_tetra_5183_36 dual_tetra_5219_36
private theorem dual_tetra_5255_36 : block (tetraOk dualG dualC dualD face) 5255 36 = true := by decide +kernel
private theorem dual_tetra_5291_36 : block (tetraOk dualG dualC dualD face) 5291 36 = true := by decide +kernel
private theorem dual_tetra_5255_72 : block (tetraOk dualG dualC dualD face) 5255 72 = true :=
  block_join (lo := 5255) (a := 36) (b := 36) dual_tetra_5255_36 dual_tetra_5291_36
private theorem dual_tetra_5183_144 : block (tetraOk dualG dualC dualD face) 5183 144 = true :=
  block_join (lo := 5183) (a := 72) (b := 72) dual_tetra_5183_72 dual_tetra_5255_72
private theorem dual_tetra_5327_36 : block (tetraOk dualG dualC dualD face) 5327 36 = true := by decide +kernel
private theorem dual_tetra_5363_36 : block (tetraOk dualG dualC dualD face) 5363 36 = true := by decide +kernel
private theorem dual_tetra_5327_72 : block (tetraOk dualG dualC dualD face) 5327 72 = true :=
  block_join (lo := 5327) (a := 36) (b := 36) dual_tetra_5327_36 dual_tetra_5363_36
private theorem dual_tetra_5399_36 : block (tetraOk dualG dualC dualD face) 5399 36 = true := by decide +kernel
private theorem dual_tetra_5435_36 : block (tetraOk dualG dualC dualD face) 5435 36 = true := by decide +kernel
private theorem dual_tetra_5399_72 : block (tetraOk dualG dualC dualD face) 5399 72 = true :=
  block_join (lo := 5399) (a := 36) (b := 36) dual_tetra_5399_36 dual_tetra_5435_36
private theorem dual_tetra_5327_144 : block (tetraOk dualG dualC dualD face) 5327 144 = true :=
  block_join (lo := 5327) (a := 72) (b := 72) dual_tetra_5327_72 dual_tetra_5399_72
private theorem dual_tetra_5183_288 : block (tetraOk dualG dualC dualD face) 5183 288 = true :=
  block_join (lo := 5183) (a := 144) (b := 144) dual_tetra_5183_144 dual_tetra_5327_144
private theorem dual_tetra_5471_36 : block (tetraOk dualG dualC dualD face) 5471 36 = true := by decide +kernel
private theorem dual_tetra_5507_36 : block (tetraOk dualG dualC dualD face) 5507 36 = true := by decide +kernel
private theorem dual_tetra_5471_72 : block (tetraOk dualG dualC dualD face) 5471 72 = true :=
  block_join (lo := 5471) (a := 36) (b := 36) dual_tetra_5471_36 dual_tetra_5507_36
private theorem dual_tetra_5543_36 : block (tetraOk dualG dualC dualD face) 5543 36 = true := by decide +kernel
private theorem dual_tetra_5579_36 : block (tetraOk dualG dualC dualD face) 5579 36 = true := by decide +kernel
private theorem dual_tetra_5543_72 : block (tetraOk dualG dualC dualD face) 5543 72 = true :=
  block_join (lo := 5543) (a := 36) (b := 36) dual_tetra_5543_36 dual_tetra_5579_36
private theorem dual_tetra_5471_144 : block (tetraOk dualG dualC dualD face) 5471 144 = true :=
  block_join (lo := 5471) (a := 72) (b := 72) dual_tetra_5471_72 dual_tetra_5543_72
private theorem dual_tetra_5615_36 : block (tetraOk dualG dualC dualD face) 5615 36 = true := by decide +kernel
private theorem dual_tetra_5651_36 : block (tetraOk dualG dualC dualD face) 5651 36 = true := by decide +kernel
private theorem dual_tetra_5615_72 : block (tetraOk dualG dualC dualD face) 5615 72 = true :=
  block_join (lo := 5615) (a := 36) (b := 36) dual_tetra_5615_36 dual_tetra_5651_36
private theorem dual_tetra_5687_36 : block (tetraOk dualG dualC dualD face) 5687 36 = true := by decide +kernel
private theorem dual_tetra_5723_36 : block (tetraOk dualG dualC dualD face) 5723 36 = true := by decide +kernel
private theorem dual_tetra_5687_72 : block (tetraOk dualG dualC dualD face) 5687 72 = true :=
  block_join (lo := 5687) (a := 36) (b := 36) dual_tetra_5687_36 dual_tetra_5723_36
private theorem dual_tetra_5615_144 : block (tetraOk dualG dualC dualD face) 5615 144 = true :=
  block_join (lo := 5615) (a := 72) (b := 72) dual_tetra_5615_72 dual_tetra_5687_72
private theorem dual_tetra_5471_288 : block (tetraOk dualG dualC dualD face) 5471 288 = true :=
  block_join (lo := 5471) (a := 144) (b := 144) dual_tetra_5471_144 dual_tetra_5615_144
private theorem dual_tetra_5183_576 : block (tetraOk dualG dualC dualD face) 5183 576 = true :=
  block_join (lo := 5183) (a := 288) (b := 288) dual_tetra_5183_288 dual_tetra_5471_288
private theorem dual_tetra_4607_1152 : block (tetraOk dualG dualC dualD face) 4607 1152 = true :=
  block_join (lo := 4607) (a := 576) (b := 576) dual_tetra_4607_576 dual_tetra_5183_576
private theorem dual_tetra_5759_36 : block (tetraOk dualG dualC dualD face) 5759 36 = true := by decide +kernel
private theorem dual_tetra_5795_36 : block (tetraOk dualG dualC dualD face) 5795 36 = true := by decide +kernel
private theorem dual_tetra_5759_72 : block (tetraOk dualG dualC dualD face) 5759 72 = true :=
  block_join (lo := 5759) (a := 36) (b := 36) dual_tetra_5759_36 dual_tetra_5795_36
private theorem dual_tetra_5831_36 : block (tetraOk dualG dualC dualD face) 5831 36 = true := by decide +kernel
private theorem dual_tetra_5867_36 : block (tetraOk dualG dualC dualD face) 5867 36 = true := by decide +kernel
private theorem dual_tetra_5831_72 : block (tetraOk dualG dualC dualD face) 5831 72 = true :=
  block_join (lo := 5831) (a := 36) (b := 36) dual_tetra_5831_36 dual_tetra_5867_36
private theorem dual_tetra_5759_144 : block (tetraOk dualG dualC dualD face) 5759 144 = true :=
  block_join (lo := 5759) (a := 72) (b := 72) dual_tetra_5759_72 dual_tetra_5831_72
private theorem dual_tetra_5903_36 : block (tetraOk dualG dualC dualD face) 5903 36 = true := by decide +kernel
private theorem dual_tetra_5939_36 : block (tetraOk dualG dualC dualD face) 5939 36 = true := by decide +kernel
private theorem dual_tetra_5903_72 : block (tetraOk dualG dualC dualD face) 5903 72 = true :=
  block_join (lo := 5903) (a := 36) (b := 36) dual_tetra_5903_36 dual_tetra_5939_36
private theorem dual_tetra_5975_36 : block (tetraOk dualG dualC dualD face) 5975 36 = true := by decide +kernel
private theorem dual_tetra_6011_36 : block (tetraOk dualG dualC dualD face) 6011 36 = true := by decide +kernel
private theorem dual_tetra_5975_72 : block (tetraOk dualG dualC dualD face) 5975 72 = true :=
  block_join (lo := 5975) (a := 36) (b := 36) dual_tetra_5975_36 dual_tetra_6011_36
private theorem dual_tetra_5903_144 : block (tetraOk dualG dualC dualD face) 5903 144 = true :=
  block_join (lo := 5903) (a := 72) (b := 72) dual_tetra_5903_72 dual_tetra_5975_72
private theorem dual_tetra_5759_288 : block (tetraOk dualG dualC dualD face) 5759 288 = true :=
  block_join (lo := 5759) (a := 144) (b := 144) dual_tetra_5759_144 dual_tetra_5903_144
private theorem dual_tetra_6047_36 : block (tetraOk dualG dualC dualD face) 6047 36 = true := by decide +kernel
private theorem dual_tetra_6083_36 : block (tetraOk dualG dualC dualD face) 6083 36 = true := by decide +kernel
private theorem dual_tetra_6047_72 : block (tetraOk dualG dualC dualD face) 6047 72 = true :=
  block_join (lo := 6047) (a := 36) (b := 36) dual_tetra_6047_36 dual_tetra_6083_36
private theorem dual_tetra_6119_36 : block (tetraOk dualG dualC dualD face) 6119 36 = true := by decide +kernel
private theorem dual_tetra_6155_36 : block (tetraOk dualG dualC dualD face) 6155 36 = true := by decide +kernel
private theorem dual_tetra_6119_72 : block (tetraOk dualG dualC dualD face) 6119 72 = true :=
  block_join (lo := 6119) (a := 36) (b := 36) dual_tetra_6119_36 dual_tetra_6155_36
private theorem dual_tetra_6047_144 : block (tetraOk dualG dualC dualD face) 6047 144 = true :=
  block_join (lo := 6047) (a := 72) (b := 72) dual_tetra_6047_72 dual_tetra_6119_72
private theorem dual_tetra_6191_36 : block (tetraOk dualG dualC dualD face) 6191 36 = true := by decide +kernel
private theorem dual_tetra_6227_36 : block (tetraOk dualG dualC dualD face) 6227 36 = true := by decide +kernel
private theorem dual_tetra_6191_72 : block (tetraOk dualG dualC dualD face) 6191 72 = true :=
  block_join (lo := 6191) (a := 36) (b := 36) dual_tetra_6191_36 dual_tetra_6227_36
private theorem dual_tetra_6263_36 : block (tetraOk dualG dualC dualD face) 6263 36 = true := by decide +kernel
private theorem dual_tetra_6299_36 : block (tetraOk dualG dualC dualD face) 6299 36 = true := by decide +kernel
private theorem dual_tetra_6263_72 : block (tetraOk dualG dualC dualD face) 6263 72 = true :=
  block_join (lo := 6263) (a := 36) (b := 36) dual_tetra_6263_36 dual_tetra_6299_36
private theorem dual_tetra_6191_144 : block (tetraOk dualG dualC dualD face) 6191 144 = true :=
  block_join (lo := 6191) (a := 72) (b := 72) dual_tetra_6191_72 dual_tetra_6263_72
private theorem dual_tetra_6047_288 : block (tetraOk dualG dualC dualD face) 6047 288 = true :=
  block_join (lo := 6047) (a := 144) (b := 144) dual_tetra_6047_144 dual_tetra_6191_144
private theorem dual_tetra_5759_576 : block (tetraOk dualG dualC dualD face) 5759 576 = true :=
  block_join (lo := 5759) (a := 288) (b := 288) dual_tetra_5759_288 dual_tetra_6047_288
private theorem dual_tetra_6335_36 : block (tetraOk dualG dualC dualD face) 6335 36 = true := by decide +kernel
private theorem dual_tetra_6371_36 : block (tetraOk dualG dualC dualD face) 6371 36 = true := by decide +kernel
private theorem dual_tetra_6335_72 : block (tetraOk dualG dualC dualD face) 6335 72 = true :=
  block_join (lo := 6335) (a := 36) (b := 36) dual_tetra_6335_36 dual_tetra_6371_36
private theorem dual_tetra_6407_36 : block (tetraOk dualG dualC dualD face) 6407 36 = true := by decide +kernel
private theorem dual_tetra_6443_36 : block (tetraOk dualG dualC dualD face) 6443 36 = true := by decide +kernel
private theorem dual_tetra_6407_72 : block (tetraOk dualG dualC dualD face) 6407 72 = true :=
  block_join (lo := 6407) (a := 36) (b := 36) dual_tetra_6407_36 dual_tetra_6443_36
private theorem dual_tetra_6335_144 : block (tetraOk dualG dualC dualD face) 6335 144 = true :=
  block_join (lo := 6335) (a := 72) (b := 72) dual_tetra_6335_72 dual_tetra_6407_72
private theorem dual_tetra_6479_36 : block (tetraOk dualG dualC dualD face) 6479 36 = true := by decide +kernel
private theorem dual_tetra_6515_36 : block (tetraOk dualG dualC dualD face) 6515 36 = true := by decide +kernel
private theorem dual_tetra_6479_72 : block (tetraOk dualG dualC dualD face) 6479 72 = true :=
  block_join (lo := 6479) (a := 36) (b := 36) dual_tetra_6479_36 dual_tetra_6515_36
private theorem dual_tetra_6551_36 : block (tetraOk dualG dualC dualD face) 6551 36 = true := by decide +kernel
private theorem dual_tetra_6587_36 : block (tetraOk dualG dualC dualD face) 6587 36 = true := by decide +kernel
private theorem dual_tetra_6551_72 : block (tetraOk dualG dualC dualD face) 6551 72 = true :=
  block_join (lo := 6551) (a := 36) (b := 36) dual_tetra_6551_36 dual_tetra_6587_36
private theorem dual_tetra_6479_144 : block (tetraOk dualG dualC dualD face) 6479 144 = true :=
  block_join (lo := 6479) (a := 72) (b := 72) dual_tetra_6479_72 dual_tetra_6551_72
private theorem dual_tetra_6335_288 : block (tetraOk dualG dualC dualD face) 6335 288 = true :=
  block_join (lo := 6335) (a := 144) (b := 144) dual_tetra_6335_144 dual_tetra_6479_144
private theorem dual_tetra_6623_36 : block (tetraOk dualG dualC dualD face) 6623 36 = true := by decide +kernel
private theorem dual_tetra_6659_36 : block (tetraOk dualG dualC dualD face) 6659 36 = true := by decide +kernel
private theorem dual_tetra_6623_72 : block (tetraOk dualG dualC dualD face) 6623 72 = true :=
  block_join (lo := 6623) (a := 36) (b := 36) dual_tetra_6623_36 dual_tetra_6659_36
private theorem dual_tetra_6695_36 : block (tetraOk dualG dualC dualD face) 6695 36 = true := by decide +kernel
private theorem dual_tetra_6731_36 : block (tetraOk dualG dualC dualD face) 6731 36 = true := by decide +kernel
private theorem dual_tetra_6695_72 : block (tetraOk dualG dualC dualD face) 6695 72 = true :=
  block_join (lo := 6695) (a := 36) (b := 36) dual_tetra_6695_36 dual_tetra_6731_36
private theorem dual_tetra_6623_144 : block (tetraOk dualG dualC dualD face) 6623 144 = true :=
  block_join (lo := 6623) (a := 72) (b := 72) dual_tetra_6623_72 dual_tetra_6695_72
private theorem dual_tetra_6767_36 : block (tetraOk dualG dualC dualD face) 6767 36 = true := by decide +kernel
private theorem dual_tetra_6803_36 : block (tetraOk dualG dualC dualD face) 6803 36 = true := by decide +kernel
private theorem dual_tetra_6767_72 : block (tetraOk dualG dualC dualD face) 6767 72 = true :=
  block_join (lo := 6767) (a := 36) (b := 36) dual_tetra_6767_36 dual_tetra_6803_36
private theorem dual_tetra_6839_36 : block (tetraOk dualG dualC dualD face) 6839 36 = true := by decide +kernel
private theorem dual_tetra_6875_36 : block (tetraOk dualG dualC dualD face) 6875 36 = true := by decide +kernel
private theorem dual_tetra_6839_72 : block (tetraOk dualG dualC dualD face) 6839 72 = true :=
  block_join (lo := 6839) (a := 36) (b := 36) dual_tetra_6839_36 dual_tetra_6875_36
private theorem dual_tetra_6767_144 : block (tetraOk dualG dualC dualD face) 6767 144 = true :=
  block_join (lo := 6767) (a := 72) (b := 72) dual_tetra_6767_72 dual_tetra_6839_72
private theorem dual_tetra_6623_288 : block (tetraOk dualG dualC dualD face) 6623 288 = true :=
  block_join (lo := 6623) (a := 144) (b := 144) dual_tetra_6623_144 dual_tetra_6767_144
private theorem dual_tetra_6335_576 : block (tetraOk dualG dualC dualD face) 6335 576 = true :=
  block_join (lo := 6335) (a := 288) (b := 288) dual_tetra_6335_288 dual_tetra_6623_288
private theorem dual_tetra_5759_1152 : block (tetraOk dualG dualC dualD face) 5759 1152 = true :=
  block_join (lo := 5759) (a := 576) (b := 576) dual_tetra_5759_576 dual_tetra_6335_576
private theorem dual_tetra_4607_2304 : block (tetraOk dualG dualC dualD face) 4607 2304 = true :=
  block_join (lo := 4607) (a := 1152) (b := 1152) dual_tetra_4607_1152 dual_tetra_5759_1152
private theorem dual_tetra_6911_36 : block (tetraOk dualG dualC dualD face) 6911 36 = true := by decide +kernel
private theorem dual_tetra_6947_36 : block (tetraOk dualG dualC dualD face) 6947 36 = true := by decide +kernel
private theorem dual_tetra_6911_72 : block (tetraOk dualG dualC dualD face) 6911 72 = true :=
  block_join (lo := 6911) (a := 36) (b := 36) dual_tetra_6911_36 dual_tetra_6947_36
private theorem dual_tetra_6983_36 : block (tetraOk dualG dualC dualD face) 6983 36 = true := by decide +kernel
private theorem dual_tetra_7019_36 : block (tetraOk dualG dualC dualD face) 7019 36 = true := by decide +kernel
private theorem dual_tetra_6983_72 : block (tetraOk dualG dualC dualD face) 6983 72 = true :=
  block_join (lo := 6983) (a := 36) (b := 36) dual_tetra_6983_36 dual_tetra_7019_36
private theorem dual_tetra_6911_144 : block (tetraOk dualG dualC dualD face) 6911 144 = true :=
  block_join (lo := 6911) (a := 72) (b := 72) dual_tetra_6911_72 dual_tetra_6983_72
private theorem dual_tetra_7055_36 : block (tetraOk dualG dualC dualD face) 7055 36 = true := by decide +kernel
private theorem dual_tetra_7091_36 : block (tetraOk dualG dualC dualD face) 7091 36 = true := by decide +kernel
private theorem dual_tetra_7055_72 : block (tetraOk dualG dualC dualD face) 7055 72 = true :=
  block_join (lo := 7055) (a := 36) (b := 36) dual_tetra_7055_36 dual_tetra_7091_36
private theorem dual_tetra_7127_36 : block (tetraOk dualG dualC dualD face) 7127 36 = true := by decide +kernel
private theorem dual_tetra_7163_36 : block (tetraOk dualG dualC dualD face) 7163 36 = true := by decide +kernel
private theorem dual_tetra_7127_72 : block (tetraOk dualG dualC dualD face) 7127 72 = true :=
  block_join (lo := 7127) (a := 36) (b := 36) dual_tetra_7127_36 dual_tetra_7163_36
private theorem dual_tetra_7055_144 : block (tetraOk dualG dualC dualD face) 7055 144 = true :=
  block_join (lo := 7055) (a := 72) (b := 72) dual_tetra_7055_72 dual_tetra_7127_72
private theorem dual_tetra_6911_288 : block (tetraOk dualG dualC dualD face) 6911 288 = true :=
  block_join (lo := 6911) (a := 144) (b := 144) dual_tetra_6911_144 dual_tetra_7055_144
private theorem dual_tetra_7199_36 : block (tetraOk dualG dualC dualD face) 7199 36 = true := by decide +kernel
private theorem dual_tetra_7235_36 : block (tetraOk dualG dualC dualD face) 7235 36 = true := by decide +kernel
private theorem dual_tetra_7199_72 : block (tetraOk dualG dualC dualD face) 7199 72 = true :=
  block_join (lo := 7199) (a := 36) (b := 36) dual_tetra_7199_36 dual_tetra_7235_36
private theorem dual_tetra_7271_36 : block (tetraOk dualG dualC dualD face) 7271 36 = true := by decide +kernel
private theorem dual_tetra_7307_36 : block (tetraOk dualG dualC dualD face) 7307 36 = true := by decide +kernel
private theorem dual_tetra_7271_72 : block (tetraOk dualG dualC dualD face) 7271 72 = true :=
  block_join (lo := 7271) (a := 36) (b := 36) dual_tetra_7271_36 dual_tetra_7307_36
private theorem dual_tetra_7199_144 : block (tetraOk dualG dualC dualD face) 7199 144 = true :=
  block_join (lo := 7199) (a := 72) (b := 72) dual_tetra_7199_72 dual_tetra_7271_72
private theorem dual_tetra_7343_36 : block (tetraOk dualG dualC dualD face) 7343 36 = true := by decide +kernel
private theorem dual_tetra_7379_36 : block (tetraOk dualG dualC dualD face) 7379 36 = true := by decide +kernel
private theorem dual_tetra_7343_72 : block (tetraOk dualG dualC dualD face) 7343 72 = true :=
  block_join (lo := 7343) (a := 36) (b := 36) dual_tetra_7343_36 dual_tetra_7379_36
private theorem dual_tetra_7415_36 : block (tetraOk dualG dualC dualD face) 7415 36 = true := by decide +kernel
private theorem dual_tetra_7451_36 : block (tetraOk dualG dualC dualD face) 7451 36 = true := by decide +kernel
private theorem dual_tetra_7415_72 : block (tetraOk dualG dualC dualD face) 7415 72 = true :=
  block_join (lo := 7415) (a := 36) (b := 36) dual_tetra_7415_36 dual_tetra_7451_36
private theorem dual_tetra_7343_144 : block (tetraOk dualG dualC dualD face) 7343 144 = true :=
  block_join (lo := 7343) (a := 72) (b := 72) dual_tetra_7343_72 dual_tetra_7415_72
private theorem dual_tetra_7199_288 : block (tetraOk dualG dualC dualD face) 7199 288 = true :=
  block_join (lo := 7199) (a := 144) (b := 144) dual_tetra_7199_144 dual_tetra_7343_144
private theorem dual_tetra_6911_576 : block (tetraOk dualG dualC dualD face) 6911 576 = true :=
  block_join (lo := 6911) (a := 288) (b := 288) dual_tetra_6911_288 dual_tetra_7199_288
private theorem dual_tetra_7487_36 : block (tetraOk dualG dualC dualD face) 7487 36 = true := by decide +kernel
private theorem dual_tetra_7523_36 : block (tetraOk dualG dualC dualD face) 7523 36 = true := by decide +kernel
private theorem dual_tetra_7487_72 : block (tetraOk dualG dualC dualD face) 7487 72 = true :=
  block_join (lo := 7487) (a := 36) (b := 36) dual_tetra_7487_36 dual_tetra_7523_36
private theorem dual_tetra_7559_36 : block (tetraOk dualG dualC dualD face) 7559 36 = true := by decide +kernel
private theorem dual_tetra_7595_36 : block (tetraOk dualG dualC dualD face) 7595 36 = true := by decide +kernel
private theorem dual_tetra_7559_72 : block (tetraOk dualG dualC dualD face) 7559 72 = true :=
  block_join (lo := 7559) (a := 36) (b := 36) dual_tetra_7559_36 dual_tetra_7595_36
private theorem dual_tetra_7487_144 : block (tetraOk dualG dualC dualD face) 7487 144 = true :=
  block_join (lo := 7487) (a := 72) (b := 72) dual_tetra_7487_72 dual_tetra_7559_72
private theorem dual_tetra_7631_36 : block (tetraOk dualG dualC dualD face) 7631 36 = true := by decide +kernel
private theorem dual_tetra_7667_36 : block (tetraOk dualG dualC dualD face) 7667 36 = true := by decide +kernel
private theorem dual_tetra_7631_72 : block (tetraOk dualG dualC dualD face) 7631 72 = true :=
  block_join (lo := 7631) (a := 36) (b := 36) dual_tetra_7631_36 dual_tetra_7667_36
private theorem dual_tetra_7703_36 : block (tetraOk dualG dualC dualD face) 7703 36 = true := by decide +kernel
private theorem dual_tetra_7739_36 : block (tetraOk dualG dualC dualD face) 7739 36 = true := by decide +kernel
private theorem dual_tetra_7703_72 : block (tetraOk dualG dualC dualD face) 7703 72 = true :=
  block_join (lo := 7703) (a := 36) (b := 36) dual_tetra_7703_36 dual_tetra_7739_36
private theorem dual_tetra_7631_144 : block (tetraOk dualG dualC dualD face) 7631 144 = true :=
  block_join (lo := 7631) (a := 72) (b := 72) dual_tetra_7631_72 dual_tetra_7703_72
private theorem dual_tetra_7487_288 : block (tetraOk dualG dualC dualD face) 7487 288 = true :=
  block_join (lo := 7487) (a := 144) (b := 144) dual_tetra_7487_144 dual_tetra_7631_144
private theorem dual_tetra_7775_36 : block (tetraOk dualG dualC dualD face) 7775 36 = true := by decide +kernel
private theorem dual_tetra_7811_36 : block (tetraOk dualG dualC dualD face) 7811 36 = true := by decide +kernel
private theorem dual_tetra_7775_72 : block (tetraOk dualG dualC dualD face) 7775 72 = true :=
  block_join (lo := 7775) (a := 36) (b := 36) dual_tetra_7775_36 dual_tetra_7811_36
private theorem dual_tetra_7847_36 : block (tetraOk dualG dualC dualD face) 7847 36 = true := by decide +kernel
private theorem dual_tetra_7883_36 : block (tetraOk dualG dualC dualD face) 7883 36 = true := by decide +kernel
private theorem dual_tetra_7847_72 : block (tetraOk dualG dualC dualD face) 7847 72 = true :=
  block_join (lo := 7847) (a := 36) (b := 36) dual_tetra_7847_36 dual_tetra_7883_36
private theorem dual_tetra_7775_144 : block (tetraOk dualG dualC dualD face) 7775 144 = true :=
  block_join (lo := 7775) (a := 72) (b := 72) dual_tetra_7775_72 dual_tetra_7847_72
private theorem dual_tetra_7919_36 : block (tetraOk dualG dualC dualD face) 7919 36 = true := by decide +kernel
private theorem dual_tetra_7955_36 : block (tetraOk dualG dualC dualD face) 7955 36 = true := by decide +kernel
private theorem dual_tetra_7919_72 : block (tetraOk dualG dualC dualD face) 7919 72 = true :=
  block_join (lo := 7919) (a := 36) (b := 36) dual_tetra_7919_36 dual_tetra_7955_36
private theorem dual_tetra_7991_36 : block (tetraOk dualG dualC dualD face) 7991 36 = true := by decide +kernel
private theorem dual_tetra_8027_36 : block (tetraOk dualG dualC dualD face) 8027 36 = true := by decide +kernel
private theorem dual_tetra_7991_72 : block (tetraOk dualG dualC dualD face) 7991 72 = true :=
  block_join (lo := 7991) (a := 36) (b := 36) dual_tetra_7991_36 dual_tetra_8027_36
private theorem dual_tetra_7919_144 : block (tetraOk dualG dualC dualD face) 7919 144 = true :=
  block_join (lo := 7919) (a := 72) (b := 72) dual_tetra_7919_72 dual_tetra_7991_72
private theorem dual_tetra_7775_288 : block (tetraOk dualG dualC dualD face) 7775 288 = true :=
  block_join (lo := 7775) (a := 144) (b := 144) dual_tetra_7775_144 dual_tetra_7919_144
private theorem dual_tetra_7487_576 : block (tetraOk dualG dualC dualD face) 7487 576 = true :=
  block_join (lo := 7487) (a := 288) (b := 288) dual_tetra_7487_288 dual_tetra_7775_288
private theorem dual_tetra_6911_1152 : block (tetraOk dualG dualC dualD face) 6911 1152 = true :=
  block_join (lo := 6911) (a := 576) (b := 576) dual_tetra_6911_576 dual_tetra_7487_576
private theorem dual_tetra_8063_36 : block (tetraOk dualG dualC dualD face) 8063 36 = true := by decide +kernel
private theorem dual_tetra_8099_36 : block (tetraOk dualG dualC dualD face) 8099 36 = true := by decide +kernel
private theorem dual_tetra_8063_72 : block (tetraOk dualG dualC dualD face) 8063 72 = true :=
  block_join (lo := 8063) (a := 36) (b := 36) dual_tetra_8063_36 dual_tetra_8099_36
private theorem dual_tetra_8135_36 : block (tetraOk dualG dualC dualD face) 8135 36 = true := by decide +kernel
private theorem dual_tetra_8171_36 : block (tetraOk dualG dualC dualD face) 8171 36 = true := by decide +kernel
private theorem dual_tetra_8135_72 : block (tetraOk dualG dualC dualD face) 8135 72 = true :=
  block_join (lo := 8135) (a := 36) (b := 36) dual_tetra_8135_36 dual_tetra_8171_36
private theorem dual_tetra_8063_144 : block (tetraOk dualG dualC dualD face) 8063 144 = true :=
  block_join (lo := 8063) (a := 72) (b := 72) dual_tetra_8063_72 dual_tetra_8135_72
private theorem dual_tetra_8207_36 : block (tetraOk dualG dualC dualD face) 8207 36 = true := by decide +kernel
private theorem dual_tetra_8243_36 : block (tetraOk dualG dualC dualD face) 8243 36 = true := by decide +kernel
private theorem dual_tetra_8207_72 : block (tetraOk dualG dualC dualD face) 8207 72 = true :=
  block_join (lo := 8207) (a := 36) (b := 36) dual_tetra_8207_36 dual_tetra_8243_36
private theorem dual_tetra_8279_36 : block (tetraOk dualG dualC dualD face) 8279 36 = true := by decide +kernel
private theorem dual_tetra_8315_36 : block (tetraOk dualG dualC dualD face) 8315 36 = true := by decide +kernel
private theorem dual_tetra_8279_72 : block (tetraOk dualG dualC dualD face) 8279 72 = true :=
  block_join (lo := 8279) (a := 36) (b := 36) dual_tetra_8279_36 dual_tetra_8315_36
private theorem dual_tetra_8207_144 : block (tetraOk dualG dualC dualD face) 8207 144 = true :=
  block_join (lo := 8207) (a := 72) (b := 72) dual_tetra_8207_72 dual_tetra_8279_72
private theorem dual_tetra_8063_288 : block (tetraOk dualG dualC dualD face) 8063 288 = true :=
  block_join (lo := 8063) (a := 144) (b := 144) dual_tetra_8063_144 dual_tetra_8207_144
private theorem dual_tetra_8351_36 : block (tetraOk dualG dualC dualD face) 8351 36 = true := by decide +kernel
private theorem dual_tetra_8387_36 : block (tetraOk dualG dualC dualD face) 8387 36 = true := by decide +kernel
private theorem dual_tetra_8351_72 : block (tetraOk dualG dualC dualD face) 8351 72 = true :=
  block_join (lo := 8351) (a := 36) (b := 36) dual_tetra_8351_36 dual_tetra_8387_36
private theorem dual_tetra_8423_36 : block (tetraOk dualG dualC dualD face) 8423 36 = true := by decide +kernel
private theorem dual_tetra_8459_36 : block (tetraOk dualG dualC dualD face) 8459 36 = true := by decide +kernel
private theorem dual_tetra_8423_72 : block (tetraOk dualG dualC dualD face) 8423 72 = true :=
  block_join (lo := 8423) (a := 36) (b := 36) dual_tetra_8423_36 dual_tetra_8459_36
private theorem dual_tetra_8351_144 : block (tetraOk dualG dualC dualD face) 8351 144 = true :=
  block_join (lo := 8351) (a := 72) (b := 72) dual_tetra_8351_72 dual_tetra_8423_72
private theorem dual_tetra_8495_36 : block (tetraOk dualG dualC dualD face) 8495 36 = true := by decide +kernel
private theorem dual_tetra_8531_36 : block (tetraOk dualG dualC dualD face) 8531 36 = true := by decide +kernel
private theorem dual_tetra_8495_72 : block (tetraOk dualG dualC dualD face) 8495 72 = true :=
  block_join (lo := 8495) (a := 36) (b := 36) dual_tetra_8495_36 dual_tetra_8531_36
private theorem dual_tetra_8567_36 : block (tetraOk dualG dualC dualD face) 8567 36 = true := by decide +kernel
private theorem dual_tetra_8603_36 : block (tetraOk dualG dualC dualD face) 8603 36 = true := by decide +kernel
private theorem dual_tetra_8567_72 : block (tetraOk dualG dualC dualD face) 8567 72 = true :=
  block_join (lo := 8567) (a := 36) (b := 36) dual_tetra_8567_36 dual_tetra_8603_36
private theorem dual_tetra_8495_144 : block (tetraOk dualG dualC dualD face) 8495 144 = true :=
  block_join (lo := 8495) (a := 72) (b := 72) dual_tetra_8495_72 dual_tetra_8567_72
private theorem dual_tetra_8351_288 : block (tetraOk dualG dualC dualD face) 8351 288 = true :=
  block_join (lo := 8351) (a := 144) (b := 144) dual_tetra_8351_144 dual_tetra_8495_144
private theorem dual_tetra_8063_576 : block (tetraOk dualG dualC dualD face) 8063 576 = true :=
  block_join (lo := 8063) (a := 288) (b := 288) dual_tetra_8063_288 dual_tetra_8351_288
private theorem dual_tetra_8639_36 : block (tetraOk dualG dualC dualD face) 8639 36 = true := by decide +kernel
private theorem dual_tetra_8675_36 : block (tetraOk dualG dualC dualD face) 8675 36 = true := by decide +kernel
private theorem dual_tetra_8639_72 : block (tetraOk dualG dualC dualD face) 8639 72 = true :=
  block_join (lo := 8639) (a := 36) (b := 36) dual_tetra_8639_36 dual_tetra_8675_36
private theorem dual_tetra_8711_36 : block (tetraOk dualG dualC dualD face) 8711 36 = true := by decide +kernel
private theorem dual_tetra_8747_36 : block (tetraOk dualG dualC dualD face) 8747 36 = true := by decide +kernel
private theorem dual_tetra_8711_72 : block (tetraOk dualG dualC dualD face) 8711 72 = true :=
  block_join (lo := 8711) (a := 36) (b := 36) dual_tetra_8711_36 dual_tetra_8747_36
private theorem dual_tetra_8639_144 : block (tetraOk dualG dualC dualD face) 8639 144 = true :=
  block_join (lo := 8639) (a := 72) (b := 72) dual_tetra_8639_72 dual_tetra_8711_72
private theorem dual_tetra_8783_36 : block (tetraOk dualG dualC dualD face) 8783 36 = true := by decide +kernel
private theorem dual_tetra_8819_36 : block (tetraOk dualG dualC dualD face) 8819 36 = true := by decide +kernel
private theorem dual_tetra_8783_72 : block (tetraOk dualG dualC dualD face) 8783 72 = true :=
  block_join (lo := 8783) (a := 36) (b := 36) dual_tetra_8783_36 dual_tetra_8819_36
private theorem dual_tetra_8855_36 : block (tetraOk dualG dualC dualD face) 8855 36 = true := by decide +kernel
private theorem dual_tetra_8891_36 : block (tetraOk dualG dualC dualD face) 8891 36 = true := by decide +kernel
private theorem dual_tetra_8855_72 : block (tetraOk dualG dualC dualD face) 8855 72 = true :=
  block_join (lo := 8855) (a := 36) (b := 36) dual_tetra_8855_36 dual_tetra_8891_36
private theorem dual_tetra_8783_144 : block (tetraOk dualG dualC dualD face) 8783 144 = true :=
  block_join (lo := 8783) (a := 72) (b := 72) dual_tetra_8783_72 dual_tetra_8855_72
private theorem dual_tetra_8639_288 : block (tetraOk dualG dualC dualD face) 8639 288 = true :=
  block_join (lo := 8639) (a := 144) (b := 144) dual_tetra_8639_144 dual_tetra_8783_144
private theorem dual_tetra_8927_36 : block (tetraOk dualG dualC dualD face) 8927 36 = true := by decide +kernel
private theorem dual_tetra_8963_36 : block (tetraOk dualG dualC dualD face) 8963 36 = true := by decide +kernel
private theorem dual_tetra_8927_72 : block (tetraOk dualG dualC dualD face) 8927 72 = true :=
  block_join (lo := 8927) (a := 36) (b := 36) dual_tetra_8927_36 dual_tetra_8963_36
private theorem dual_tetra_8999_36 : block (tetraOk dualG dualC dualD face) 8999 36 = true := by decide +kernel
private theorem dual_tetra_9035_36 : block (tetraOk dualG dualC dualD face) 9035 36 = true := by decide +kernel
private theorem dual_tetra_8999_72 : block (tetraOk dualG dualC dualD face) 8999 72 = true :=
  block_join (lo := 8999) (a := 36) (b := 36) dual_tetra_8999_36 dual_tetra_9035_36
private theorem dual_tetra_8927_144 : block (tetraOk dualG dualC dualD face) 8927 144 = true :=
  block_join (lo := 8927) (a := 72) (b := 72) dual_tetra_8927_72 dual_tetra_8999_72
private theorem dual_tetra_9071_36 : block (tetraOk dualG dualC dualD face) 9071 36 = true := by decide +kernel
private theorem dual_tetra_9107_36 : block (tetraOk dualG dualC dualD face) 9107 36 = true := by decide +kernel
private theorem dual_tetra_9071_72 : block (tetraOk dualG dualC dualD face) 9071 72 = true :=
  block_join (lo := 9071) (a := 36) (b := 36) dual_tetra_9071_36 dual_tetra_9107_36
private theorem dual_tetra_9143_36 : block (tetraOk dualG dualC dualD face) 9143 36 = true := by decide +kernel
private theorem dual_tetra_9179_36 : block (tetraOk dualG dualC dualD face) 9179 36 = true := by decide +kernel
private theorem dual_tetra_9143_72 : block (tetraOk dualG dualC dualD face) 9143 72 = true :=
  block_join (lo := 9143) (a := 36) (b := 36) dual_tetra_9143_36 dual_tetra_9179_36
private theorem dual_tetra_9071_144 : block (tetraOk dualG dualC dualD face) 9071 144 = true :=
  block_join (lo := 9071) (a := 72) (b := 72) dual_tetra_9071_72 dual_tetra_9143_72
private theorem dual_tetra_8927_288 : block (tetraOk dualG dualC dualD face) 8927 288 = true :=
  block_join (lo := 8927) (a := 144) (b := 144) dual_tetra_8927_144 dual_tetra_9071_144
private theorem dual_tetra_8639_576 : block (tetraOk dualG dualC dualD face) 8639 576 = true :=
  block_join (lo := 8639) (a := 288) (b := 288) dual_tetra_8639_288 dual_tetra_8927_288
private theorem dual_tetra_8063_1152 : block (tetraOk dualG dualC dualD face) 8063 1152 = true :=
  block_join (lo := 8063) (a := 576) (b := 576) dual_tetra_8063_576 dual_tetra_8639_576
private theorem dual_tetra_6911_2304 : block (tetraOk dualG dualC dualD face) 6911 2304 = true :=
  block_join (lo := 6911) (a := 1152) (b := 1152) dual_tetra_6911_1152 dual_tetra_8063_1152
private theorem dual_tetra_4607_4608 : block (tetraOk dualG dualC dualD face) 4607 4608 = true :=
  block_join (lo := 4607) (a := 2304) (b := 2304) dual_tetra_4607_2304 dual_tetra_6911_2304
private theorem dual_tetra_0_9215 : block (tetraOk dualG dualC dualD face) 0 9215 = true :=
  block_join (lo := 0) (a := 4607) (b := 4608) dual_tetra_0_4607 dual_tetra_4607_4608

theorem dual_tetra : ∀ u, (tetraOk dualG dualC dualD face) u = true := all_checked dual_tetra_0_9215

end TensorFrontiers.TR10.Cubic.Instance

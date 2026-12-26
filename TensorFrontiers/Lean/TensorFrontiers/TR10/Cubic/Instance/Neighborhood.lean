module

public import TensorFrontiers.TR10.Cubic.Instance.Adjacency
public import TensorFrontiers.TR10.Cubic.Graph

/-! Every neighbor bit is witnessed by a common tetrahedron. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


private theorem neighborhood_0_22 : block (Graph.adjCheck face inc adj) 0 22 = true := by decide +kernel
private theorem neighborhood_22_22 : block (Graph.adjCheck face inc adj) 22 22 = true := by decide +kernel
private theorem neighborhood_0_44 : block (Graph.adjCheck face inc adj) 0 44 = true :=
  block_join (lo := 0) (a := 22) (b := 22) neighborhood_0_22 neighborhood_22_22
private theorem neighborhood_44_22 : block (Graph.adjCheck face inc adj) 44 22 = true := by decide +kernel
private theorem neighborhood_66_23 : block (Graph.adjCheck face inc adj) 66 23 = true := by decide +kernel
private theorem neighborhood_44_45 : block (Graph.adjCheck face inc adj) 44 45 = true :=
  block_join (lo := 44) (a := 22) (b := 23) neighborhood_44_22 neighborhood_66_23
private theorem neighborhood_0_89 : block (Graph.adjCheck face inc adj) 0 89 = true :=
  block_join (lo := 0) (a := 44) (b := 45) neighborhood_0_44 neighborhood_44_45
private theorem neighborhood_89_22 : block (Graph.adjCheck face inc adj) 89 22 = true := by decide +kernel
private theorem neighborhood_111_22 : block (Graph.adjCheck face inc adj) 111 22 = true := by decide +kernel
private theorem neighborhood_89_44 : block (Graph.adjCheck face inc adj) 89 44 = true :=
  block_join (lo := 89) (a := 22) (b := 22) neighborhood_89_22 neighborhood_111_22
private theorem neighborhood_133_22 : block (Graph.adjCheck face inc adj) 133 22 = true := by decide +kernel
private theorem neighborhood_155_23 : block (Graph.adjCheck face inc adj) 155 23 = true := by decide +kernel
private theorem neighborhood_133_45 : block (Graph.adjCheck face inc adj) 133 45 = true :=
  block_join (lo := 133) (a := 22) (b := 23) neighborhood_133_22 neighborhood_155_23
private theorem neighborhood_89_89 : block (Graph.adjCheck face inc adj) 89 89 = true :=
  block_join (lo := 89) (a := 44) (b := 45) neighborhood_89_44 neighborhood_133_45
private theorem neighborhood_0_178 : block (Graph.adjCheck face inc adj) 0 178 = true :=
  block_join (lo := 0) (a := 89) (b := 89) neighborhood_0_89 neighborhood_89_89
private theorem neighborhood_178_22 : block (Graph.adjCheck face inc adj) 178 22 = true := by decide +kernel
private theorem neighborhood_200_22 : block (Graph.adjCheck face inc adj) 200 22 = true := by decide +kernel
private theorem neighborhood_178_44 : block (Graph.adjCheck face inc adj) 178 44 = true :=
  block_join (lo := 178) (a := 22) (b := 22) neighborhood_178_22 neighborhood_200_22
private theorem neighborhood_222_22 : block (Graph.adjCheck face inc adj) 222 22 = true := by decide +kernel
private theorem neighborhood_244_23 : block (Graph.adjCheck face inc adj) 244 23 = true := by decide +kernel
private theorem neighborhood_222_45 : block (Graph.adjCheck face inc adj) 222 45 = true :=
  block_join (lo := 222) (a := 22) (b := 23) neighborhood_222_22 neighborhood_244_23
private theorem neighborhood_178_89 : block (Graph.adjCheck face inc adj) 178 89 = true :=
  block_join (lo := 178) (a := 44) (b := 45) neighborhood_178_44 neighborhood_222_45
private theorem neighborhood_267_22 : block (Graph.adjCheck face inc adj) 267 22 = true := by decide +kernel
private theorem neighborhood_289_23 : block (Graph.adjCheck face inc adj) 289 23 = true := by decide +kernel
private theorem neighborhood_267_45 : block (Graph.adjCheck face inc adj) 267 45 = true :=
  block_join (lo := 267) (a := 22) (b := 23) neighborhood_267_22 neighborhood_289_23
private theorem neighborhood_312_22 : block (Graph.adjCheck face inc adj) 312 22 = true := by decide +kernel
private theorem neighborhood_334_23 : block (Graph.adjCheck face inc adj) 334 23 = true := by decide +kernel
private theorem neighborhood_312_45 : block (Graph.adjCheck face inc adj) 312 45 = true :=
  block_join (lo := 312) (a := 22) (b := 23) neighborhood_312_22 neighborhood_334_23
private theorem neighborhood_267_90 : block (Graph.adjCheck face inc adj) 267 90 = true :=
  block_join (lo := 267) (a := 45) (b := 45) neighborhood_267_45 neighborhood_312_45
private theorem neighborhood_178_179 : block (Graph.adjCheck face inc adj) 178 179 = true :=
  block_join (lo := 178) (a := 89) (b := 90) neighborhood_178_89 neighborhood_267_90
private theorem neighborhood_0_357 : block (Graph.adjCheck face inc adj) 0 357 = true :=
  block_join (lo := 0) (a := 178) (b := 179) neighborhood_0_178 neighborhood_178_179
private theorem neighborhood_357_22 : block (Graph.adjCheck face inc adj) 357 22 = true := by decide +kernel
private theorem neighborhood_379_22 : block (Graph.adjCheck face inc adj) 379 22 = true := by decide +kernel
private theorem neighborhood_357_44 : block (Graph.adjCheck face inc adj) 357 44 = true :=
  block_join (lo := 357) (a := 22) (b := 22) neighborhood_357_22 neighborhood_379_22
private theorem neighborhood_401_22 : block (Graph.adjCheck face inc adj) 401 22 = true := by decide +kernel
private theorem neighborhood_423_23 : block (Graph.adjCheck face inc adj) 423 23 = true := by decide +kernel
private theorem neighborhood_401_45 : block (Graph.adjCheck face inc adj) 401 45 = true :=
  block_join (lo := 401) (a := 22) (b := 23) neighborhood_401_22 neighborhood_423_23
private theorem neighborhood_357_89 : block (Graph.adjCheck face inc adj) 357 89 = true :=
  block_join (lo := 357) (a := 44) (b := 45) neighborhood_357_44 neighborhood_401_45
private theorem neighborhood_446_22 : block (Graph.adjCheck face inc adj) 446 22 = true := by decide +kernel
private theorem neighborhood_468_22 : block (Graph.adjCheck face inc adj) 468 22 = true := by decide +kernel
private theorem neighborhood_446_44 : block (Graph.adjCheck face inc adj) 446 44 = true :=
  block_join (lo := 446) (a := 22) (b := 22) neighborhood_446_22 neighborhood_468_22
private theorem neighborhood_490_22 : block (Graph.adjCheck face inc adj) 490 22 = true := by decide +kernel
private theorem neighborhood_512_23 : block (Graph.adjCheck face inc adj) 512 23 = true := by decide +kernel
private theorem neighborhood_490_45 : block (Graph.adjCheck face inc adj) 490 45 = true :=
  block_join (lo := 490) (a := 22) (b := 23) neighborhood_490_22 neighborhood_512_23
private theorem neighborhood_446_89 : block (Graph.adjCheck face inc adj) 446 89 = true :=
  block_join (lo := 446) (a := 44) (b := 45) neighborhood_446_44 neighborhood_490_45
private theorem neighborhood_357_178 : block (Graph.adjCheck face inc adj) 357 178 = true :=
  block_join (lo := 357) (a := 89) (b := 89) neighborhood_357_89 neighborhood_446_89
private theorem neighborhood_535_22 : block (Graph.adjCheck face inc adj) 535 22 = true := by decide +kernel
private theorem neighborhood_557_22 : block (Graph.adjCheck face inc adj) 557 22 = true := by decide +kernel
private theorem neighborhood_535_44 : block (Graph.adjCheck face inc adj) 535 44 = true :=
  block_join (lo := 535) (a := 22) (b := 22) neighborhood_535_22 neighborhood_557_22
private theorem neighborhood_579_22 : block (Graph.adjCheck face inc adj) 579 22 = true := by decide +kernel
private theorem neighborhood_601_23 : block (Graph.adjCheck face inc adj) 601 23 = true := by decide +kernel
private theorem neighborhood_579_45 : block (Graph.adjCheck face inc adj) 579 45 = true :=
  block_join (lo := 579) (a := 22) (b := 23) neighborhood_579_22 neighborhood_601_23
private theorem neighborhood_535_89 : block (Graph.adjCheck face inc adj) 535 89 = true :=
  block_join (lo := 535) (a := 44) (b := 45) neighborhood_535_44 neighborhood_579_45
private theorem neighborhood_624_22 : block (Graph.adjCheck face inc adj) 624 22 = true := by decide +kernel
private theorem neighborhood_646_23 : block (Graph.adjCheck face inc adj) 646 23 = true := by decide +kernel
private theorem neighborhood_624_45 : block (Graph.adjCheck face inc adj) 624 45 = true :=
  block_join (lo := 624) (a := 22) (b := 23) neighborhood_624_22 neighborhood_646_23
private theorem neighborhood_669_22 : block (Graph.adjCheck face inc adj) 669 22 = true := by decide +kernel
private theorem neighborhood_691_23 : block (Graph.adjCheck face inc adj) 691 23 = true := by decide +kernel
private theorem neighborhood_669_45 : block (Graph.adjCheck face inc adj) 669 45 = true :=
  block_join (lo := 669) (a := 22) (b := 23) neighborhood_669_22 neighborhood_691_23
private theorem neighborhood_624_90 : block (Graph.adjCheck face inc adj) 624 90 = true :=
  block_join (lo := 624) (a := 45) (b := 45) neighborhood_624_45 neighborhood_669_45
private theorem neighborhood_535_179 : block (Graph.adjCheck face inc adj) 535 179 = true :=
  block_join (lo := 535) (a := 89) (b := 90) neighborhood_535_89 neighborhood_624_90
private theorem neighborhood_357_357 : block (Graph.adjCheck face inc adj) 357 357 = true :=
  block_join (lo := 357) (a := 178) (b := 179) neighborhood_357_178 neighborhood_535_179
private theorem neighborhood_0_714 : block (Graph.adjCheck face inc adj) 0 714 = true :=
  block_join (lo := 0) (a := 357) (b := 357) neighborhood_0_357 neighborhood_357_357
private theorem neighborhood_714_22 : block (Graph.adjCheck face inc adj) 714 22 = true := by decide +kernel
private theorem neighborhood_736_22 : block (Graph.adjCheck face inc adj) 736 22 = true := by decide +kernel
private theorem neighborhood_714_44 : block (Graph.adjCheck face inc adj) 714 44 = true :=
  block_join (lo := 714) (a := 22) (b := 22) neighborhood_714_22 neighborhood_736_22
private theorem neighborhood_758_22 : block (Graph.adjCheck face inc adj) 758 22 = true := by decide +kernel
private theorem neighborhood_780_23 : block (Graph.adjCheck face inc adj) 780 23 = true := by decide +kernel
private theorem neighborhood_758_45 : block (Graph.adjCheck face inc adj) 758 45 = true :=
  block_join (lo := 758) (a := 22) (b := 23) neighborhood_758_22 neighborhood_780_23
private theorem neighborhood_714_89 : block (Graph.adjCheck face inc adj) 714 89 = true :=
  block_join (lo := 714) (a := 44) (b := 45) neighborhood_714_44 neighborhood_758_45
private theorem neighborhood_803_22 : block (Graph.adjCheck face inc adj) 803 22 = true := by decide +kernel
private theorem neighborhood_825_22 : block (Graph.adjCheck face inc adj) 825 22 = true := by decide +kernel
private theorem neighborhood_803_44 : block (Graph.adjCheck face inc adj) 803 44 = true :=
  block_join (lo := 803) (a := 22) (b := 22) neighborhood_803_22 neighborhood_825_22
private theorem neighborhood_847_22 : block (Graph.adjCheck face inc adj) 847 22 = true := by decide +kernel
private theorem neighborhood_869_23 : block (Graph.adjCheck face inc adj) 869 23 = true := by decide +kernel
private theorem neighborhood_847_45 : block (Graph.adjCheck face inc adj) 847 45 = true :=
  block_join (lo := 847) (a := 22) (b := 23) neighborhood_847_22 neighborhood_869_23
private theorem neighborhood_803_89 : block (Graph.adjCheck face inc adj) 803 89 = true :=
  block_join (lo := 803) (a := 44) (b := 45) neighborhood_803_44 neighborhood_847_45
private theorem neighborhood_714_178 : block (Graph.adjCheck face inc adj) 714 178 = true :=
  block_join (lo := 714) (a := 89) (b := 89) neighborhood_714_89 neighborhood_803_89
private theorem neighborhood_892_22 : block (Graph.adjCheck face inc adj) 892 22 = true := by decide +kernel
private theorem neighborhood_914_22 : block (Graph.adjCheck face inc adj) 914 22 = true := by decide +kernel
private theorem neighborhood_892_44 : block (Graph.adjCheck face inc adj) 892 44 = true :=
  block_join (lo := 892) (a := 22) (b := 22) neighborhood_892_22 neighborhood_914_22
private theorem neighborhood_936_22 : block (Graph.adjCheck face inc adj) 936 22 = true := by decide +kernel
private theorem neighborhood_958_23 : block (Graph.adjCheck face inc adj) 958 23 = true := by decide +kernel
private theorem neighborhood_936_45 : block (Graph.adjCheck face inc adj) 936 45 = true :=
  block_join (lo := 936) (a := 22) (b := 23) neighborhood_936_22 neighborhood_958_23
private theorem neighborhood_892_89 : block (Graph.adjCheck face inc adj) 892 89 = true :=
  block_join (lo := 892) (a := 44) (b := 45) neighborhood_892_44 neighborhood_936_45
private theorem neighborhood_981_22 : block (Graph.adjCheck face inc adj) 981 22 = true := by decide +kernel
private theorem neighborhood_1003_23 : block (Graph.adjCheck face inc adj) 1003 23 = true := by decide +kernel
private theorem neighborhood_981_45 : block (Graph.adjCheck face inc adj) 981 45 = true :=
  block_join (lo := 981) (a := 22) (b := 23) neighborhood_981_22 neighborhood_1003_23
private theorem neighborhood_1026_22 : block (Graph.adjCheck face inc adj) 1026 22 = true := by decide +kernel
private theorem neighborhood_1048_23 : block (Graph.adjCheck face inc adj) 1048 23 = true := by decide +kernel
private theorem neighborhood_1026_45 : block (Graph.adjCheck face inc adj) 1026 45 = true :=
  block_join (lo := 1026) (a := 22) (b := 23) neighborhood_1026_22 neighborhood_1048_23
private theorem neighborhood_981_90 : block (Graph.adjCheck face inc adj) 981 90 = true :=
  block_join (lo := 981) (a := 45) (b := 45) neighborhood_981_45 neighborhood_1026_45
private theorem neighborhood_892_179 : block (Graph.adjCheck face inc adj) 892 179 = true :=
  block_join (lo := 892) (a := 89) (b := 90) neighborhood_892_89 neighborhood_981_90
private theorem neighborhood_714_357 : block (Graph.adjCheck face inc adj) 714 357 = true :=
  block_join (lo := 714) (a := 178) (b := 179) neighborhood_714_178 neighborhood_892_179
private theorem neighborhood_1071_22 : block (Graph.adjCheck face inc adj) 1071 22 = true := by decide +kernel
private theorem neighborhood_1093_22 : block (Graph.adjCheck face inc adj) 1093 22 = true := by decide +kernel
private theorem neighborhood_1071_44 : block (Graph.adjCheck face inc adj) 1071 44 = true :=
  block_join (lo := 1071) (a := 22) (b := 22) neighborhood_1071_22 neighborhood_1093_22
private theorem neighborhood_1115_22 : block (Graph.adjCheck face inc adj) 1115 22 = true := by decide +kernel
private theorem neighborhood_1137_23 : block (Graph.adjCheck face inc adj) 1137 23 = true := by decide +kernel
private theorem neighborhood_1115_45 : block (Graph.adjCheck face inc adj) 1115 45 = true :=
  block_join (lo := 1115) (a := 22) (b := 23) neighborhood_1115_22 neighborhood_1137_23
private theorem neighborhood_1071_89 : block (Graph.adjCheck face inc adj) 1071 89 = true :=
  block_join (lo := 1071) (a := 44) (b := 45) neighborhood_1071_44 neighborhood_1115_45
private theorem neighborhood_1160_22 : block (Graph.adjCheck face inc adj) 1160 22 = true := by decide +kernel
private theorem neighborhood_1182_22 : block (Graph.adjCheck face inc adj) 1182 22 = true := by decide +kernel
private theorem neighborhood_1160_44 : block (Graph.adjCheck face inc adj) 1160 44 = true :=
  block_join (lo := 1160) (a := 22) (b := 22) neighborhood_1160_22 neighborhood_1182_22
private theorem neighborhood_1204_22 : block (Graph.adjCheck face inc adj) 1204 22 = true := by decide +kernel
private theorem neighborhood_1226_23 : block (Graph.adjCheck face inc adj) 1226 23 = true := by decide +kernel
private theorem neighborhood_1204_45 : block (Graph.adjCheck face inc adj) 1204 45 = true :=
  block_join (lo := 1204) (a := 22) (b := 23) neighborhood_1204_22 neighborhood_1226_23
private theorem neighborhood_1160_89 : block (Graph.adjCheck face inc adj) 1160 89 = true :=
  block_join (lo := 1160) (a := 44) (b := 45) neighborhood_1160_44 neighborhood_1204_45
private theorem neighborhood_1071_178 : block (Graph.adjCheck face inc adj) 1071 178 = true :=
  block_join (lo := 1071) (a := 89) (b := 89) neighborhood_1071_89 neighborhood_1160_89
private theorem neighborhood_1249_22 : block (Graph.adjCheck face inc adj) 1249 22 = true := by decide +kernel
private theorem neighborhood_1271_22 : block (Graph.adjCheck face inc adj) 1271 22 = true := by decide +kernel
private theorem neighborhood_1249_44 : block (Graph.adjCheck face inc adj) 1249 44 = true :=
  block_join (lo := 1249) (a := 22) (b := 22) neighborhood_1249_22 neighborhood_1271_22
private theorem neighborhood_1293_22 : block (Graph.adjCheck face inc adj) 1293 22 = true := by decide +kernel
private theorem neighborhood_1315_23 : block (Graph.adjCheck face inc adj) 1315 23 = true := by decide +kernel
private theorem neighborhood_1293_45 : block (Graph.adjCheck face inc adj) 1293 45 = true :=
  block_join (lo := 1293) (a := 22) (b := 23) neighborhood_1293_22 neighborhood_1315_23
private theorem neighborhood_1249_89 : block (Graph.adjCheck face inc adj) 1249 89 = true :=
  block_join (lo := 1249) (a := 44) (b := 45) neighborhood_1249_44 neighborhood_1293_45
private theorem neighborhood_1338_22 : block (Graph.adjCheck face inc adj) 1338 22 = true := by decide +kernel
private theorem neighborhood_1360_23 : block (Graph.adjCheck face inc adj) 1360 23 = true := by decide +kernel
private theorem neighborhood_1338_45 : block (Graph.adjCheck face inc adj) 1338 45 = true :=
  block_join (lo := 1338) (a := 22) (b := 23) neighborhood_1338_22 neighborhood_1360_23
private theorem neighborhood_1383_22 : block (Graph.adjCheck face inc adj) 1383 22 = true := by decide +kernel
private theorem neighborhood_1405_23 : block (Graph.adjCheck face inc adj) 1405 23 = true := by decide +kernel
private theorem neighborhood_1383_45 : block (Graph.adjCheck face inc adj) 1383 45 = true :=
  block_join (lo := 1383) (a := 22) (b := 23) neighborhood_1383_22 neighborhood_1405_23
private theorem neighborhood_1338_90 : block (Graph.adjCheck face inc adj) 1338 90 = true :=
  block_join (lo := 1338) (a := 45) (b := 45) neighborhood_1338_45 neighborhood_1383_45
private theorem neighborhood_1249_179 : block (Graph.adjCheck face inc adj) 1249 179 = true :=
  block_join (lo := 1249) (a := 89) (b := 90) neighborhood_1249_89 neighborhood_1338_90
private theorem neighborhood_1071_357 : block (Graph.adjCheck face inc adj) 1071 357 = true :=
  block_join (lo := 1071) (a := 178) (b := 179) neighborhood_1071_178 neighborhood_1249_179
private theorem neighborhood_714_714 : block (Graph.adjCheck face inc adj) 714 714 = true :=
  block_join (lo := 714) (a := 357) (b := 357) neighborhood_714_357 neighborhood_1071_357
private theorem neighborhood_0_1428 : block (Graph.adjCheck face inc adj) 0 1428 = true :=
  block_join (lo := 0) (a := 714) (b := 714) neighborhood_0_714 neighborhood_714_714

theorem neighborhood : ∀ u, (Graph.adjCheck face inc adj) u = true := all_checked neighborhood_0_1428

end TensorFrontiers.TR10.Cubic.Instance

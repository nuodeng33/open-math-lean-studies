module

public import TensorFrontiers.TR10.Cubic.Instance.Stars
public import TensorFrontiers.TR10.Cubic.Verify.Incidence

/-! Exactly four vertex incidences per tetrahedron in total. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


private theorem scanned_0_22 : block (incidence face inc) 0 22 = true := by decide +kernel
private theorem scanned_22_22 : block (incidence face inc) 22 22 = true := by decide +kernel
private theorem scanned_0_44 : block (incidence face inc) 0 44 = true :=
  block_join (lo := 0) (a := 22) (b := 22) scanned_0_22 scanned_22_22
private theorem scanned_44_22 : block (incidence face inc) 44 22 = true := by decide +kernel
private theorem scanned_66_23 : block (incidence face inc) 66 23 = true := by decide +kernel
private theorem scanned_44_45 : block (incidence face inc) 44 45 = true :=
  block_join (lo := 44) (a := 22) (b := 23) scanned_44_22 scanned_66_23
private theorem scanned_0_89 : block (incidence face inc) 0 89 = true :=
  block_join (lo := 0) (a := 44) (b := 45) scanned_0_44 scanned_44_45
private theorem scanned_89_22 : block (incidence face inc) 89 22 = true := by decide +kernel
private theorem scanned_111_22 : block (incidence face inc) 111 22 = true := by decide +kernel
private theorem scanned_89_44 : block (incidence face inc) 89 44 = true :=
  block_join (lo := 89) (a := 22) (b := 22) scanned_89_22 scanned_111_22
private theorem scanned_133_22 : block (incidence face inc) 133 22 = true := by decide +kernel
private theorem scanned_155_23 : block (incidence face inc) 155 23 = true := by decide +kernel
private theorem scanned_133_45 : block (incidence face inc) 133 45 = true :=
  block_join (lo := 133) (a := 22) (b := 23) scanned_133_22 scanned_155_23
private theorem scanned_89_89 : block (incidence face inc) 89 89 = true :=
  block_join (lo := 89) (a := 44) (b := 45) scanned_89_44 scanned_133_45
private theorem scanned_0_178 : block (incidence face inc) 0 178 = true :=
  block_join (lo := 0) (a := 89) (b := 89) scanned_0_89 scanned_89_89
private theorem scanned_178_22 : block (incidence face inc) 178 22 = true := by decide +kernel
private theorem scanned_200_22 : block (incidence face inc) 200 22 = true := by decide +kernel
private theorem scanned_178_44 : block (incidence face inc) 178 44 = true :=
  block_join (lo := 178) (a := 22) (b := 22) scanned_178_22 scanned_200_22
private theorem scanned_222_22 : block (incidence face inc) 222 22 = true := by decide +kernel
private theorem scanned_244_23 : block (incidence face inc) 244 23 = true := by decide +kernel
private theorem scanned_222_45 : block (incidence face inc) 222 45 = true :=
  block_join (lo := 222) (a := 22) (b := 23) scanned_222_22 scanned_244_23
private theorem scanned_178_89 : block (incidence face inc) 178 89 = true :=
  block_join (lo := 178) (a := 44) (b := 45) scanned_178_44 scanned_222_45
private theorem scanned_267_22 : block (incidence face inc) 267 22 = true := by decide +kernel
private theorem scanned_289_23 : block (incidence face inc) 289 23 = true := by decide +kernel
private theorem scanned_267_45 : block (incidence face inc) 267 45 = true :=
  block_join (lo := 267) (a := 22) (b := 23) scanned_267_22 scanned_289_23
private theorem scanned_312_22 : block (incidence face inc) 312 22 = true := by decide +kernel
private theorem scanned_334_23 : block (incidence face inc) 334 23 = true := by decide +kernel
private theorem scanned_312_45 : block (incidence face inc) 312 45 = true :=
  block_join (lo := 312) (a := 22) (b := 23) scanned_312_22 scanned_334_23
private theorem scanned_267_90 : block (incidence face inc) 267 90 = true :=
  block_join (lo := 267) (a := 45) (b := 45) scanned_267_45 scanned_312_45
private theorem scanned_178_179 : block (incidence face inc) 178 179 = true :=
  block_join (lo := 178) (a := 89) (b := 90) scanned_178_89 scanned_267_90
private theorem scanned_0_357 : block (incidence face inc) 0 357 = true :=
  block_join (lo := 0) (a := 178) (b := 179) scanned_0_178 scanned_178_179
private theorem scanned_357_22 : block (incidence face inc) 357 22 = true := by decide +kernel
private theorem scanned_379_22 : block (incidence face inc) 379 22 = true := by decide +kernel
private theorem scanned_357_44 : block (incidence face inc) 357 44 = true :=
  block_join (lo := 357) (a := 22) (b := 22) scanned_357_22 scanned_379_22
private theorem scanned_401_22 : block (incidence face inc) 401 22 = true := by decide +kernel
private theorem scanned_423_23 : block (incidence face inc) 423 23 = true := by decide +kernel
private theorem scanned_401_45 : block (incidence face inc) 401 45 = true :=
  block_join (lo := 401) (a := 22) (b := 23) scanned_401_22 scanned_423_23
private theorem scanned_357_89 : block (incidence face inc) 357 89 = true :=
  block_join (lo := 357) (a := 44) (b := 45) scanned_357_44 scanned_401_45
private theorem scanned_446_22 : block (incidence face inc) 446 22 = true := by decide +kernel
private theorem scanned_468_22 : block (incidence face inc) 468 22 = true := by decide +kernel
private theorem scanned_446_44 : block (incidence face inc) 446 44 = true :=
  block_join (lo := 446) (a := 22) (b := 22) scanned_446_22 scanned_468_22
private theorem scanned_490_22 : block (incidence face inc) 490 22 = true := by decide +kernel
private theorem scanned_512_23 : block (incidence face inc) 512 23 = true := by decide +kernel
private theorem scanned_490_45 : block (incidence face inc) 490 45 = true :=
  block_join (lo := 490) (a := 22) (b := 23) scanned_490_22 scanned_512_23
private theorem scanned_446_89 : block (incidence face inc) 446 89 = true :=
  block_join (lo := 446) (a := 44) (b := 45) scanned_446_44 scanned_490_45
private theorem scanned_357_178 : block (incidence face inc) 357 178 = true :=
  block_join (lo := 357) (a := 89) (b := 89) scanned_357_89 scanned_446_89
private theorem scanned_535_22 : block (incidence face inc) 535 22 = true := by decide +kernel
private theorem scanned_557_22 : block (incidence face inc) 557 22 = true := by decide +kernel
private theorem scanned_535_44 : block (incidence face inc) 535 44 = true :=
  block_join (lo := 535) (a := 22) (b := 22) scanned_535_22 scanned_557_22
private theorem scanned_579_22 : block (incidence face inc) 579 22 = true := by decide +kernel
private theorem scanned_601_23 : block (incidence face inc) 601 23 = true := by decide +kernel
private theorem scanned_579_45 : block (incidence face inc) 579 45 = true :=
  block_join (lo := 579) (a := 22) (b := 23) scanned_579_22 scanned_601_23
private theorem scanned_535_89 : block (incidence face inc) 535 89 = true :=
  block_join (lo := 535) (a := 44) (b := 45) scanned_535_44 scanned_579_45
private theorem scanned_624_22 : block (incidence face inc) 624 22 = true := by decide +kernel
private theorem scanned_646_23 : block (incidence face inc) 646 23 = true := by decide +kernel
private theorem scanned_624_45 : block (incidence face inc) 624 45 = true :=
  block_join (lo := 624) (a := 22) (b := 23) scanned_624_22 scanned_646_23
private theorem scanned_669_22 : block (incidence face inc) 669 22 = true := by decide +kernel
private theorem scanned_691_23 : block (incidence face inc) 691 23 = true := by decide +kernel
private theorem scanned_669_45 : block (incidence face inc) 669 45 = true :=
  block_join (lo := 669) (a := 22) (b := 23) scanned_669_22 scanned_691_23
private theorem scanned_624_90 : block (incidence face inc) 624 90 = true :=
  block_join (lo := 624) (a := 45) (b := 45) scanned_624_45 scanned_669_45
private theorem scanned_535_179 : block (incidence face inc) 535 179 = true :=
  block_join (lo := 535) (a := 89) (b := 90) scanned_535_89 scanned_624_90
private theorem scanned_357_357 : block (incidence face inc) 357 357 = true :=
  block_join (lo := 357) (a := 178) (b := 179) scanned_357_178 scanned_535_179
private theorem scanned_0_714 : block (incidence face inc) 0 714 = true :=
  block_join (lo := 0) (a := 357) (b := 357) scanned_0_357 scanned_357_357
private theorem scanned_714_22 : block (incidence face inc) 714 22 = true := by decide +kernel
private theorem scanned_736_22 : block (incidence face inc) 736 22 = true := by decide +kernel
private theorem scanned_714_44 : block (incidence face inc) 714 44 = true :=
  block_join (lo := 714) (a := 22) (b := 22) scanned_714_22 scanned_736_22
private theorem scanned_758_22 : block (incidence face inc) 758 22 = true := by decide +kernel
private theorem scanned_780_23 : block (incidence face inc) 780 23 = true := by decide +kernel
private theorem scanned_758_45 : block (incidence face inc) 758 45 = true :=
  block_join (lo := 758) (a := 22) (b := 23) scanned_758_22 scanned_780_23
private theorem scanned_714_89 : block (incidence face inc) 714 89 = true :=
  block_join (lo := 714) (a := 44) (b := 45) scanned_714_44 scanned_758_45
private theorem scanned_803_22 : block (incidence face inc) 803 22 = true := by decide +kernel
private theorem scanned_825_22 : block (incidence face inc) 825 22 = true := by decide +kernel
private theorem scanned_803_44 : block (incidence face inc) 803 44 = true :=
  block_join (lo := 803) (a := 22) (b := 22) scanned_803_22 scanned_825_22
private theorem scanned_847_22 : block (incidence face inc) 847 22 = true := by decide +kernel
private theorem scanned_869_23 : block (incidence face inc) 869 23 = true := by decide +kernel
private theorem scanned_847_45 : block (incidence face inc) 847 45 = true :=
  block_join (lo := 847) (a := 22) (b := 23) scanned_847_22 scanned_869_23
private theorem scanned_803_89 : block (incidence face inc) 803 89 = true :=
  block_join (lo := 803) (a := 44) (b := 45) scanned_803_44 scanned_847_45
private theorem scanned_714_178 : block (incidence face inc) 714 178 = true :=
  block_join (lo := 714) (a := 89) (b := 89) scanned_714_89 scanned_803_89
private theorem scanned_892_22 : block (incidence face inc) 892 22 = true := by decide +kernel
private theorem scanned_914_22 : block (incidence face inc) 914 22 = true := by decide +kernel
private theorem scanned_892_44 : block (incidence face inc) 892 44 = true :=
  block_join (lo := 892) (a := 22) (b := 22) scanned_892_22 scanned_914_22
private theorem scanned_936_22 : block (incidence face inc) 936 22 = true := by decide +kernel
private theorem scanned_958_23 : block (incidence face inc) 958 23 = true := by decide +kernel
private theorem scanned_936_45 : block (incidence face inc) 936 45 = true :=
  block_join (lo := 936) (a := 22) (b := 23) scanned_936_22 scanned_958_23
private theorem scanned_892_89 : block (incidence face inc) 892 89 = true :=
  block_join (lo := 892) (a := 44) (b := 45) scanned_892_44 scanned_936_45
private theorem scanned_981_22 : block (incidence face inc) 981 22 = true := by decide +kernel
private theorem scanned_1003_23 : block (incidence face inc) 1003 23 = true := by decide +kernel
private theorem scanned_981_45 : block (incidence face inc) 981 45 = true :=
  block_join (lo := 981) (a := 22) (b := 23) scanned_981_22 scanned_1003_23
private theorem scanned_1026_22 : block (incidence face inc) 1026 22 = true := by decide +kernel
private theorem scanned_1048_23 : block (incidence face inc) 1048 23 = true := by decide +kernel
private theorem scanned_1026_45 : block (incidence face inc) 1026 45 = true :=
  block_join (lo := 1026) (a := 22) (b := 23) scanned_1026_22 scanned_1048_23
private theorem scanned_981_90 : block (incidence face inc) 981 90 = true :=
  block_join (lo := 981) (a := 45) (b := 45) scanned_981_45 scanned_1026_45
private theorem scanned_892_179 : block (incidence face inc) 892 179 = true :=
  block_join (lo := 892) (a := 89) (b := 90) scanned_892_89 scanned_981_90
private theorem scanned_714_357 : block (incidence face inc) 714 357 = true :=
  block_join (lo := 714) (a := 178) (b := 179) scanned_714_178 scanned_892_179
private theorem scanned_1071_22 : block (incidence face inc) 1071 22 = true := by decide +kernel
private theorem scanned_1093_22 : block (incidence face inc) 1093 22 = true := by decide +kernel
private theorem scanned_1071_44 : block (incidence face inc) 1071 44 = true :=
  block_join (lo := 1071) (a := 22) (b := 22) scanned_1071_22 scanned_1093_22
private theorem scanned_1115_22 : block (incidence face inc) 1115 22 = true := by decide +kernel
private theorem scanned_1137_23 : block (incidence face inc) 1137 23 = true := by decide +kernel
private theorem scanned_1115_45 : block (incidence face inc) 1115 45 = true :=
  block_join (lo := 1115) (a := 22) (b := 23) scanned_1115_22 scanned_1137_23
private theorem scanned_1071_89 : block (incidence face inc) 1071 89 = true :=
  block_join (lo := 1071) (a := 44) (b := 45) scanned_1071_44 scanned_1115_45
private theorem scanned_1160_22 : block (incidence face inc) 1160 22 = true := by decide +kernel
private theorem scanned_1182_22 : block (incidence face inc) 1182 22 = true := by decide +kernel
private theorem scanned_1160_44 : block (incidence face inc) 1160 44 = true :=
  block_join (lo := 1160) (a := 22) (b := 22) scanned_1160_22 scanned_1182_22
private theorem scanned_1204_22 : block (incidence face inc) 1204 22 = true := by decide +kernel
private theorem scanned_1226_23 : block (incidence face inc) 1226 23 = true := by decide +kernel
private theorem scanned_1204_45 : block (incidence face inc) 1204 45 = true :=
  block_join (lo := 1204) (a := 22) (b := 23) scanned_1204_22 scanned_1226_23
private theorem scanned_1160_89 : block (incidence face inc) 1160 89 = true :=
  block_join (lo := 1160) (a := 44) (b := 45) scanned_1160_44 scanned_1204_45
private theorem scanned_1071_178 : block (incidence face inc) 1071 178 = true :=
  block_join (lo := 1071) (a := 89) (b := 89) scanned_1071_89 scanned_1160_89
private theorem scanned_1249_22 : block (incidence face inc) 1249 22 = true := by decide +kernel
private theorem scanned_1271_22 : block (incidence face inc) 1271 22 = true := by decide +kernel
private theorem scanned_1249_44 : block (incidence face inc) 1249 44 = true :=
  block_join (lo := 1249) (a := 22) (b := 22) scanned_1249_22 scanned_1271_22
private theorem scanned_1293_22 : block (incidence face inc) 1293 22 = true := by decide +kernel
private theorem scanned_1315_23 : block (incidence face inc) 1315 23 = true := by decide +kernel
private theorem scanned_1293_45 : block (incidence face inc) 1293 45 = true :=
  block_join (lo := 1293) (a := 22) (b := 23) scanned_1293_22 scanned_1315_23
private theorem scanned_1249_89 : block (incidence face inc) 1249 89 = true :=
  block_join (lo := 1249) (a := 44) (b := 45) scanned_1249_44 scanned_1293_45
private theorem scanned_1338_22 : block (incidence face inc) 1338 22 = true := by decide +kernel
private theorem scanned_1360_23 : block (incidence face inc) 1360 23 = true := by decide +kernel
private theorem scanned_1338_45 : block (incidence face inc) 1338 45 = true :=
  block_join (lo := 1338) (a := 22) (b := 23) scanned_1338_22 scanned_1360_23
private theorem scanned_1383_22 : block (incidence face inc) 1383 22 = true := by decide +kernel
private theorem scanned_1405_23 : block (incidence face inc) 1405 23 = true := by decide +kernel
private theorem scanned_1383_45 : block (incidence face inc) 1383 45 = true :=
  block_join (lo := 1383) (a := 22) (b := 23) scanned_1383_22 scanned_1405_23
private theorem scanned_1338_90 : block (incidence face inc) 1338 90 = true :=
  block_join (lo := 1338) (a := 45) (b := 45) scanned_1338_45 scanned_1383_45
private theorem scanned_1249_179 : block (incidence face inc) 1249 179 = true :=
  block_join (lo := 1249) (a := 89) (b := 90) scanned_1249_89 scanned_1338_90
private theorem scanned_1071_357 : block (incidence face inc) 1071 357 = true :=
  block_join (lo := 1071) (a := 178) (b := 179) scanned_1071_178 scanned_1249_179
private theorem scanned_714_714 : block (incidence face inc) 714 714 = true :=
  block_join (lo := 714) (a := 357) (b := 357) scanned_714_357 scanned_1071_357
private theorem scanned_0_1428 : block (incidence face inc) 0 1428 = true :=
  block_join (lo := 0) (a := 714) (b := 714) scanned_0_714 scanned_714_714

theorem scanned : ∀ u, (incidence face inc) u = true := all_checked scanned_0_1428

private theorem numInc_0_44 : subtotal (sizeOfRow inc) 0 44 = 1122 := by decide +kernel
private theorem numInc_44_45 : subtotal (sizeOfRow inc) 44 45 = 1068 := by decide +kernel
private theorem numInc_0_89 : subtotal (sizeOfRow inc) 0 89 = 2190 :=
  subtotal_join (lo := 0) (a := 44) (b := 45) numInc_0_44 numInc_44_45
private theorem numInc_89_44 : subtotal (sizeOfRow inc) 89 44 = 1056 := by decide +kernel
private theorem numInc_133_45 : subtotal (sizeOfRow inc) 133 45 = 1106 := by decide +kernel
private theorem numInc_89_89 : subtotal (sizeOfRow inc) 89 89 = 2162 :=
  subtotal_join (lo := 89) (a := 44) (b := 45) numInc_89_44 numInc_133_45
private theorem numInc_0_178 : subtotal (sizeOfRow inc) 0 178 = 4352 :=
  subtotal_join (lo := 0) (a := 89) (b := 89) numInc_0_89 numInc_89_89
private theorem numInc_178_44 : subtotal (sizeOfRow inc) 178 44 = 594 := by decide +kernel
private theorem numInc_222_45 : subtotal (sizeOfRow inc) 222 45 = 1004 := by decide +kernel
private theorem numInc_178_89 : subtotal (sizeOfRow inc) 178 89 = 1598 :=
  subtotal_join (lo := 178) (a := 44) (b := 45) numInc_178_44 numInc_222_45
private theorem numInc_267_45 : subtotal (sizeOfRow inc) 267 45 = 1346 := by decide +kernel
private theorem numInc_312_45 : subtotal (sizeOfRow inc) 312 45 = 1086 := by decide +kernel
private theorem numInc_267_90 : subtotal (sizeOfRow inc) 267 90 = 2432 :=
  subtotal_join (lo := 267) (a := 45) (b := 45) numInc_267_45 numInc_312_45
private theorem numInc_178_179 : subtotal (sizeOfRow inc) 178 179 = 4030 :=
  subtotal_join (lo := 178) (a := 89) (b := 90) numInc_178_89 numInc_267_90
private theorem numInc_0_357 : subtotal (sizeOfRow inc) 0 357 = 8382 :=
  subtotal_join (lo := 0) (a := 178) (b := 179) numInc_0_178 numInc_178_179
private theorem numInc_357_44 : subtotal (sizeOfRow inc) 357 44 = 1242 := by decide +kernel
private theorem numInc_401_45 : subtotal (sizeOfRow inc) 401 45 = 1256 := by decide +kernel
private theorem numInc_357_89 : subtotal (sizeOfRow inc) 357 89 = 2498 :=
  subtotal_join (lo := 357) (a := 44) (b := 45) numInc_357_44 numInc_401_45
private theorem numInc_446_44 : subtotal (sizeOfRow inc) 446 44 = 1120 := by decide +kernel
private theorem numInc_490_45 : subtotal (sizeOfRow inc) 490 45 = 1130 := by decide +kernel
private theorem numInc_446_89 : subtotal (sizeOfRow inc) 446 89 = 2250 :=
  subtotal_join (lo := 446) (a := 44) (b := 45) numInc_446_44 numInc_490_45
private theorem numInc_357_178 : subtotal (sizeOfRow inc) 357 178 = 4748 :=
  subtotal_join (lo := 357) (a := 89) (b := 89) numInc_357_89 numInc_446_89
private theorem numInc_535_44 : subtotal (sizeOfRow inc) 535 44 = 1056 := by decide +kernel
private theorem numInc_579_45 : subtotal (sizeOfRow inc) 579 45 = 1260 := by decide +kernel
private theorem numInc_535_89 : subtotal (sizeOfRow inc) 535 89 = 2316 :=
  subtotal_join (lo := 535) (a := 44) (b := 45) numInc_535_44 numInc_579_45
private theorem numInc_624_45 : subtotal (sizeOfRow inc) 624 45 = 1196 := by decide +kernel
private theorem numInc_669_45 : subtotal (sizeOfRow inc) 669 45 = 1038 := by decide +kernel
private theorem numInc_624_90 : subtotal (sizeOfRow inc) 624 90 = 2234 :=
  subtotal_join (lo := 624) (a := 45) (b := 45) numInc_624_45 numInc_669_45
private theorem numInc_535_179 : subtotal (sizeOfRow inc) 535 179 = 4550 :=
  subtotal_join (lo := 535) (a := 89) (b := 90) numInc_535_89 numInc_624_90
private theorem numInc_357_357 : subtotal (sizeOfRow inc) 357 357 = 9298 :=
  subtotal_join (lo := 357) (a := 178) (b := 179) numInc_357_178 numInc_535_179
private theorem numInc_0_714 : subtotal (sizeOfRow inc) 0 714 = 17680 :=
  subtotal_join (lo := 0) (a := 357) (b := 357) numInc_0_357 numInc_357_357
private theorem numInc_714_44 : subtotal (sizeOfRow inc) 714 44 = 1020 := by decide +kernel
private theorem numInc_758_45 : subtotal (sizeOfRow inc) 758 45 = 1284 := by decide +kernel
private theorem numInc_714_89 : subtotal (sizeOfRow inc) 714 89 = 2304 :=
  subtotal_join (lo := 714) (a := 44) (b := 45) numInc_714_44 numInc_758_45
private theorem numInc_803_44 : subtotal (sizeOfRow inc) 803 44 = 740 := by decide +kernel
private theorem numInc_847_45 : subtotal (sizeOfRow inc) 847 45 = 680 := by decide +kernel
private theorem numInc_803_89 : subtotal (sizeOfRow inc) 803 89 = 1420 :=
  subtotal_join (lo := 803) (a := 44) (b := 45) numInc_803_44 numInc_847_45
private theorem numInc_714_178 : subtotal (sizeOfRow inc) 714 178 = 3724 :=
  subtotal_join (lo := 714) (a := 89) (b := 89) numInc_714_89 numInc_803_89
private theorem numInc_892_44 : subtotal (sizeOfRow inc) 892 44 = 1392 := by decide +kernel
private theorem numInc_936_45 : subtotal (sizeOfRow inc) 936 45 = 1470 := by decide +kernel
private theorem numInc_892_89 : subtotal (sizeOfRow inc) 892 89 = 2862 :=
  subtotal_join (lo := 892) (a := 44) (b := 45) numInc_892_44 numInc_936_45
private theorem numInc_981_45 : subtotal (sizeOfRow inc) 981 45 = 1628 := by decide +kernel
private theorem numInc_1026_45 : subtotal (sizeOfRow inc) 1026 45 = 1302 := by decide +kernel
private theorem numInc_981_90 : subtotal (sizeOfRow inc) 981 90 = 2930 :=
  subtotal_join (lo := 981) (a := 45) (b := 45) numInc_981_45 numInc_1026_45
private theorem numInc_892_179 : subtotal (sizeOfRow inc) 892 179 = 5792 :=
  subtotal_join (lo := 892) (a := 89) (b := 90) numInc_892_89 numInc_981_90
private theorem numInc_714_357 : subtotal (sizeOfRow inc) 714 357 = 9516 :=
  subtotal_join (lo := 714) (a := 178) (b := 179) numInc_714_178 numInc_892_179
private theorem numInc_1071_44 : subtotal (sizeOfRow inc) 1071 44 = 1200 := by decide +kernel
private theorem numInc_1115_45 : subtotal (sizeOfRow inc) 1115 45 = 1208 := by decide +kernel
private theorem numInc_1071_89 : subtotal (sizeOfRow inc) 1071 89 = 2408 :=
  subtotal_join (lo := 1071) (a := 44) (b := 45) numInc_1071_44 numInc_1115_45
private theorem numInc_1160_44 : subtotal (sizeOfRow inc) 1160 44 = 1160 := by decide +kernel
private theorem numInc_1204_45 : subtotal (sizeOfRow inc) 1204 45 = 968 := by decide +kernel
private theorem numInc_1160_89 : subtotal (sizeOfRow inc) 1160 89 = 2128 :=
  subtotal_join (lo := 1160) (a := 44) (b := 45) numInc_1160_44 numInc_1204_45
private theorem numInc_1071_178 : subtotal (sizeOfRow inc) 1071 178 = 4536 :=
  subtotal_join (lo := 1071) (a := 89) (b := 89) numInc_1071_89 numInc_1160_89
private theorem numInc_1249_44 : subtotal (sizeOfRow inc) 1249 44 = 1654 := by decide +kernel
private theorem numInc_1293_45 : subtotal (sizeOfRow inc) 1293 45 = 1232 := by decide +kernel
private theorem numInc_1249_89 : subtotal (sizeOfRow inc) 1249 89 = 2886 :=
  subtotal_join (lo := 1249) (a := 44) (b := 45) numInc_1249_44 numInc_1293_45
private theorem numInc_1338_45 : subtotal (sizeOfRow inc) 1338 45 = 1070 := by decide +kernel
private theorem numInc_1383_45 : subtotal (sizeOfRow inc) 1383 45 = 1172 := by decide +kernel
private theorem numInc_1338_90 : subtotal (sizeOfRow inc) 1338 90 = 2242 :=
  subtotal_join (lo := 1338) (a := 45) (b := 45) numInc_1338_45 numInc_1383_45
private theorem numInc_1249_179 : subtotal (sizeOfRow inc) 1249 179 = 5128 :=
  subtotal_join (lo := 1249) (a := 89) (b := 90) numInc_1249_89 numInc_1338_90
private theorem numInc_1071_357 : subtotal (sizeOfRow inc) 1071 357 = 9664 :=
  subtotal_join (lo := 1071) (a := 178) (b := 179) numInc_1071_178 numInc_1249_179
private theorem numInc_714_714 : subtotal (sizeOfRow inc) 714 714 = 19180 :=
  subtotal_join (lo := 714) (a := 357) (b := 357) numInc_714_357 numInc_1071_357
private theorem numInc_0_1428 : subtotal (sizeOfRow inc) 0 1428 = 36860 :=
  subtotal_join (lo := 0) (a := 714) (b := 714) numInc_0_714 numInc_714_714

theorem numInc : (∑ u, (sizeOfRow inc) u) = 36860 :=
  total_checked numInc_0_1428

end TensorFrontiers.TR10.Cubic.Instance

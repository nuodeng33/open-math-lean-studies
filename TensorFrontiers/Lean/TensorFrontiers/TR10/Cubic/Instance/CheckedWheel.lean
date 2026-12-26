module

public import TensorFrontiers.TR10.Cubic.Instance.Atlas

/-! Kernel check of the wheel tables. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

open Normalize.Sparse

private theorem dual_wheel_0_20 : block (wheelOk dualG dualD face inc) 0 20 = true := by decide +kernel
private theorem dual_wheel_20_21 : block (wheelOk dualG dualD face inc) 20 21 = true := by decide +kernel
private theorem dual_wheel_0_41 : block (wheelOk dualG dualD face inc) 0 41 = true :=
  block_join (lo := 0) (a := 20) (b := 21) dual_wheel_0_20 dual_wheel_20_21
private theorem dual_wheel_41_21 : block (wheelOk dualG dualD face inc) 41 21 = true := by decide +kernel
private theorem dual_wheel_62_21 : block (wheelOk dualG dualD face inc) 62 21 = true := by decide +kernel
private theorem dual_wheel_41_42 : block (wheelOk dualG dualD face inc) 41 42 = true :=
  block_join (lo := 41) (a := 21) (b := 21) dual_wheel_41_21 dual_wheel_62_21
private theorem dual_wheel_0_83 : block (wheelOk dualG dualD face inc) 0 83 = true :=
  block_join (lo := 0) (a := 41) (b := 42) dual_wheel_0_41 dual_wheel_41_42
private theorem dual_wheel_83_20 : block (wheelOk dualG dualD face inc) 83 20 = true := by decide +kernel
private theorem dual_wheel_103_21 : block (wheelOk dualG dualD face inc) 103 21 = true := by decide +kernel
private theorem dual_wheel_83_41 : block (wheelOk dualG dualD face inc) 83 41 = true :=
  block_join (lo := 83) (a := 20) (b := 21) dual_wheel_83_20 dual_wheel_103_21
private theorem dual_wheel_124_21 : block (wheelOk dualG dualD face inc) 124 21 = true := by decide +kernel
private theorem dual_wheel_145_21 : block (wheelOk dualG dualD face inc) 145 21 = true := by decide +kernel
private theorem dual_wheel_124_42 : block (wheelOk dualG dualD face inc) 124 42 = true :=
  block_join (lo := 124) (a := 21) (b := 21) dual_wheel_124_21 dual_wheel_145_21
private theorem dual_wheel_83_83 : block (wheelOk dualG dualD face inc) 83 83 = true :=
  block_join (lo := 83) (a := 41) (b := 42) dual_wheel_83_41 dual_wheel_124_42
private theorem dual_wheel_0_166 : block (wheelOk dualG dualD face inc) 0 166 = true :=
  block_join (lo := 0) (a := 83) (b := 83) dual_wheel_0_83 dual_wheel_83_83
private theorem dual_wheel_166_20 : block (wheelOk dualG dualD face inc) 166 20 = true := by decide +kernel
private theorem dual_wheel_186_21 : block (wheelOk dualG dualD face inc) 186 21 = true := by decide +kernel
private theorem dual_wheel_166_41 : block (wheelOk dualG dualD face inc) 166 41 = true :=
  block_join (lo := 166) (a := 20) (b := 21) dual_wheel_166_20 dual_wheel_186_21
private theorem dual_wheel_207_21 : block (wheelOk dualG dualD face inc) 207 21 = true := by decide +kernel
private theorem dual_wheel_228_21 : block (wheelOk dualG dualD face inc) 228 21 = true := by decide +kernel
private theorem dual_wheel_207_42 : block (wheelOk dualG dualD face inc) 207 42 = true :=
  block_join (lo := 207) (a := 21) (b := 21) dual_wheel_207_21 dual_wheel_228_21
private theorem dual_wheel_166_83 : block (wheelOk dualG dualD face inc) 166 83 = true :=
  block_join (lo := 166) (a := 41) (b := 42) dual_wheel_166_41 dual_wheel_207_42
private theorem dual_wheel_249_20 : block (wheelOk dualG dualD face inc) 249 20 = true := by decide +kernel
private theorem dual_wheel_269_21 : block (wheelOk dualG dualD face inc) 269 21 = true := by decide +kernel
private theorem dual_wheel_249_41 : block (wheelOk dualG dualD face inc) 249 41 = true :=
  block_join (lo := 249) (a := 20) (b := 21) dual_wheel_249_20 dual_wheel_269_21
private theorem dual_wheel_290_21 : block (wheelOk dualG dualD face inc) 290 21 = true := by decide +kernel
private theorem dual_wheel_311_21 : block (wheelOk dualG dualD face inc) 311 21 = true := by decide +kernel
private theorem dual_wheel_290_42 : block (wheelOk dualG dualD face inc) 290 42 = true :=
  block_join (lo := 290) (a := 21) (b := 21) dual_wheel_290_21 dual_wheel_311_21
private theorem dual_wheel_249_83 : block (wheelOk dualG dualD face inc) 249 83 = true :=
  block_join (lo := 249) (a := 41) (b := 42) dual_wheel_249_41 dual_wheel_290_42
private theorem dual_wheel_166_166 : block (wheelOk dualG dualD face inc) 166 166 = true :=
  block_join (lo := 166) (a := 83) (b := 83) dual_wheel_166_83 dual_wheel_249_83
private theorem dual_wheel_0_332 : block (wheelOk dualG dualD face inc) 0 332 = true :=
  block_join (lo := 0) (a := 166) (b := 166) dual_wheel_0_166 dual_wheel_166_166
private theorem dual_wheel_332_20 : block (wheelOk dualG dualD face inc) 332 20 = true := by decide +kernel
private theorem dual_wheel_352_21 : block (wheelOk dualG dualD face inc) 352 21 = true := by decide +kernel
private theorem dual_wheel_332_41 : block (wheelOk dualG dualD face inc) 332 41 = true :=
  block_join (lo := 332) (a := 20) (b := 21) dual_wheel_332_20 dual_wheel_352_21
private theorem dual_wheel_373_21 : block (wheelOk dualG dualD face inc) 373 21 = true := by decide +kernel
private theorem dual_wheel_394_21 : block (wheelOk dualG dualD face inc) 394 21 = true := by decide +kernel
private theorem dual_wheel_373_42 : block (wheelOk dualG dualD face inc) 373 42 = true :=
  block_join (lo := 373) (a := 21) (b := 21) dual_wheel_373_21 dual_wheel_394_21
private theorem dual_wheel_332_83 : block (wheelOk dualG dualD face inc) 332 83 = true :=
  block_join (lo := 332) (a := 41) (b := 42) dual_wheel_332_41 dual_wheel_373_42
private theorem dual_wheel_415_20 : block (wheelOk dualG dualD face inc) 415 20 = true := by decide +kernel
private theorem dual_wheel_435_21 : block (wheelOk dualG dualD face inc) 435 21 = true := by decide +kernel
private theorem dual_wheel_415_41 : block (wheelOk dualG dualD face inc) 415 41 = true :=
  block_join (lo := 415) (a := 20) (b := 21) dual_wheel_415_20 dual_wheel_435_21
private theorem dual_wheel_456_21 : block (wheelOk dualG dualD face inc) 456 21 = true := by decide +kernel
private theorem dual_wheel_477_21 : block (wheelOk dualG dualD face inc) 477 21 = true := by decide +kernel
private theorem dual_wheel_456_42 : block (wheelOk dualG dualD face inc) 456 42 = true :=
  block_join (lo := 456) (a := 21) (b := 21) dual_wheel_456_21 dual_wheel_477_21
private theorem dual_wheel_415_83 : block (wheelOk dualG dualD face inc) 415 83 = true :=
  block_join (lo := 415) (a := 41) (b := 42) dual_wheel_415_41 dual_wheel_456_42
private theorem dual_wheel_332_166 : block (wheelOk dualG dualD face inc) 332 166 = true :=
  block_join (lo := 332) (a := 83) (b := 83) dual_wheel_332_83 dual_wheel_415_83
private theorem dual_wheel_498_20 : block (wheelOk dualG dualD face inc) 498 20 = true := by decide +kernel
private theorem dual_wheel_518_21 : block (wheelOk dualG dualD face inc) 518 21 = true := by decide +kernel
private theorem dual_wheel_498_41 : block (wheelOk dualG dualD face inc) 498 41 = true :=
  block_join (lo := 498) (a := 20) (b := 21) dual_wheel_498_20 dual_wheel_518_21
private theorem dual_wheel_539_21 : block (wheelOk dualG dualD face inc) 539 21 = true := by decide +kernel
private theorem dual_wheel_560_21 : block (wheelOk dualG dualD face inc) 560 21 = true := by decide +kernel
private theorem dual_wheel_539_42 : block (wheelOk dualG dualD face inc) 539 42 = true :=
  block_join (lo := 539) (a := 21) (b := 21) dual_wheel_539_21 dual_wheel_560_21
private theorem dual_wheel_498_83 : block (wheelOk dualG dualD face inc) 498 83 = true :=
  block_join (lo := 498) (a := 41) (b := 42) dual_wheel_498_41 dual_wheel_539_42
private theorem dual_wheel_581_21 : block (wheelOk dualG dualD face inc) 581 21 = true := by decide +kernel
private theorem dual_wheel_602_21 : block (wheelOk dualG dualD face inc) 602 21 = true := by decide +kernel
private theorem dual_wheel_581_42 : block (wheelOk dualG dualD face inc) 581 42 = true :=
  block_join (lo := 581) (a := 21) (b := 21) dual_wheel_581_21 dual_wheel_602_21
private theorem dual_wheel_623_21 : block (wheelOk dualG dualD face inc) 623 21 = true := by decide +kernel
private theorem dual_wheel_644_21 : block (wheelOk dualG dualD face inc) 644 21 = true := by decide +kernel
private theorem dual_wheel_623_42 : block (wheelOk dualG dualD face inc) 623 42 = true :=
  block_join (lo := 623) (a := 21) (b := 21) dual_wheel_623_21 dual_wheel_644_21
private theorem dual_wheel_581_84 : block (wheelOk dualG dualD face inc) 581 84 = true :=
  block_join (lo := 581) (a := 42) (b := 42) dual_wheel_581_42 dual_wheel_623_42
private theorem dual_wheel_498_167 : block (wheelOk dualG dualD face inc) 498 167 = true :=
  block_join (lo := 498) (a := 83) (b := 84) dual_wheel_498_83 dual_wheel_581_84
private theorem dual_wheel_332_333 : block (wheelOk dualG dualD face inc) 332 333 = true :=
  block_join (lo := 332) (a := 166) (b := 167) dual_wheel_332_166 dual_wheel_498_167
private theorem dual_wheel_0_665 : block (wheelOk dualG dualD face inc) 0 665 = true :=
  block_join (lo := 0) (a := 332) (b := 333) dual_wheel_0_332 dual_wheel_332_333
private theorem dual_wheel_665_20 : block (wheelOk dualG dualD face inc) 665 20 = true := by decide +kernel
private theorem dual_wheel_685_21 : block (wheelOk dualG dualD face inc) 685 21 = true := by decide +kernel
private theorem dual_wheel_665_41 : block (wheelOk dualG dualD face inc) 665 41 = true :=
  block_join (lo := 665) (a := 20) (b := 21) dual_wheel_665_20 dual_wheel_685_21
private theorem dual_wheel_706_21 : block (wheelOk dualG dualD face inc) 706 21 = true := by decide +kernel
private theorem dual_wheel_727_21 : block (wheelOk dualG dualD face inc) 727 21 = true := by decide +kernel
private theorem dual_wheel_706_42 : block (wheelOk dualG dualD face inc) 706 42 = true :=
  block_join (lo := 706) (a := 21) (b := 21) dual_wheel_706_21 dual_wheel_727_21
private theorem dual_wheel_665_83 : block (wheelOk dualG dualD face inc) 665 83 = true :=
  block_join (lo := 665) (a := 41) (b := 42) dual_wheel_665_41 dual_wheel_706_42
private theorem dual_wheel_748_20 : block (wheelOk dualG dualD face inc) 748 20 = true := by decide +kernel
private theorem dual_wheel_768_21 : block (wheelOk dualG dualD face inc) 768 21 = true := by decide +kernel
private theorem dual_wheel_748_41 : block (wheelOk dualG dualD face inc) 748 41 = true :=
  block_join (lo := 748) (a := 20) (b := 21) dual_wheel_748_20 dual_wheel_768_21
private theorem dual_wheel_789_21 : block (wheelOk dualG dualD face inc) 789 21 = true := by decide +kernel
private theorem dual_wheel_810_21 : block (wheelOk dualG dualD face inc) 810 21 = true := by decide +kernel
private theorem dual_wheel_789_42 : block (wheelOk dualG dualD face inc) 789 42 = true :=
  block_join (lo := 789) (a := 21) (b := 21) dual_wheel_789_21 dual_wheel_810_21
private theorem dual_wheel_748_83 : block (wheelOk dualG dualD face inc) 748 83 = true :=
  block_join (lo := 748) (a := 41) (b := 42) dual_wheel_748_41 dual_wheel_789_42
private theorem dual_wheel_665_166 : block (wheelOk dualG dualD face inc) 665 166 = true :=
  block_join (lo := 665) (a := 83) (b := 83) dual_wheel_665_83 dual_wheel_748_83
private theorem dual_wheel_831_20 : block (wheelOk dualG dualD face inc) 831 20 = true := by decide +kernel
private theorem dual_wheel_851_21 : block (wheelOk dualG dualD face inc) 851 21 = true := by decide +kernel
private theorem dual_wheel_831_41 : block (wheelOk dualG dualD face inc) 831 41 = true :=
  block_join (lo := 831) (a := 20) (b := 21) dual_wheel_831_20 dual_wheel_851_21
private theorem dual_wheel_872_21 : block (wheelOk dualG dualD face inc) 872 21 = true := by decide +kernel
private theorem dual_wheel_893_21 : block (wheelOk dualG dualD face inc) 893 21 = true := by decide +kernel
private theorem dual_wheel_872_42 : block (wheelOk dualG dualD face inc) 872 42 = true :=
  block_join (lo := 872) (a := 21) (b := 21) dual_wheel_872_21 dual_wheel_893_21
private theorem dual_wheel_831_83 : block (wheelOk dualG dualD face inc) 831 83 = true :=
  block_join (lo := 831) (a := 41) (b := 42) dual_wheel_831_41 dual_wheel_872_42
private theorem dual_wheel_914_20 : block (wheelOk dualG dualD face inc) 914 20 = true := by decide +kernel
private theorem dual_wheel_934_21 : block (wheelOk dualG dualD face inc) 934 21 = true := by decide +kernel
private theorem dual_wheel_914_41 : block (wheelOk dualG dualD face inc) 914 41 = true :=
  block_join (lo := 914) (a := 20) (b := 21) dual_wheel_914_20 dual_wheel_934_21
private theorem dual_wheel_955_21 : block (wheelOk dualG dualD face inc) 955 21 = true := by decide +kernel
private theorem dual_wheel_976_21 : block (wheelOk dualG dualD face inc) 976 21 = true := by decide +kernel
private theorem dual_wheel_955_42 : block (wheelOk dualG dualD face inc) 955 42 = true :=
  block_join (lo := 955) (a := 21) (b := 21) dual_wheel_955_21 dual_wheel_976_21
private theorem dual_wheel_914_83 : block (wheelOk dualG dualD face inc) 914 83 = true :=
  block_join (lo := 914) (a := 41) (b := 42) dual_wheel_914_41 dual_wheel_955_42
private theorem dual_wheel_831_166 : block (wheelOk dualG dualD face inc) 831 166 = true :=
  block_join (lo := 831) (a := 83) (b := 83) dual_wheel_831_83 dual_wheel_914_83
private theorem dual_wheel_665_332 : block (wheelOk dualG dualD face inc) 665 332 = true :=
  block_join (lo := 665) (a := 166) (b := 166) dual_wheel_665_166 dual_wheel_831_166
private theorem dual_wheel_997_20 : block (wheelOk dualG dualD face inc) 997 20 = true := by decide +kernel
private theorem dual_wheel_1017_21 : block (wheelOk dualG dualD face inc) 1017 21 = true := by decide +kernel
private theorem dual_wheel_997_41 : block (wheelOk dualG dualD face inc) 997 41 = true :=
  block_join (lo := 997) (a := 20) (b := 21) dual_wheel_997_20 dual_wheel_1017_21
private theorem dual_wheel_1038_21 : block (wheelOk dualG dualD face inc) 1038 21 = true := by decide +kernel
private theorem dual_wheel_1059_21 : block (wheelOk dualG dualD face inc) 1059 21 = true := by decide +kernel
private theorem dual_wheel_1038_42 : block (wheelOk dualG dualD face inc) 1038 42 = true :=
  block_join (lo := 1038) (a := 21) (b := 21) dual_wheel_1038_21 dual_wheel_1059_21
private theorem dual_wheel_997_83 : block (wheelOk dualG dualD face inc) 997 83 = true :=
  block_join (lo := 997) (a := 41) (b := 42) dual_wheel_997_41 dual_wheel_1038_42
private theorem dual_wheel_1080_20 : block (wheelOk dualG dualD face inc) 1080 20 = true := by decide +kernel
private theorem dual_wheel_1100_21 : block (wheelOk dualG dualD face inc) 1100 21 = true := by decide +kernel
private theorem dual_wheel_1080_41 : block (wheelOk dualG dualD face inc) 1080 41 = true :=
  block_join (lo := 1080) (a := 20) (b := 21) dual_wheel_1080_20 dual_wheel_1100_21
private theorem dual_wheel_1121_21 : block (wheelOk dualG dualD face inc) 1121 21 = true := by decide +kernel
private theorem dual_wheel_1142_21 : block (wheelOk dualG dualD face inc) 1142 21 = true := by decide +kernel
private theorem dual_wheel_1121_42 : block (wheelOk dualG dualD face inc) 1121 42 = true :=
  block_join (lo := 1121) (a := 21) (b := 21) dual_wheel_1121_21 dual_wheel_1142_21
private theorem dual_wheel_1080_83 : block (wheelOk dualG dualD face inc) 1080 83 = true :=
  block_join (lo := 1080) (a := 41) (b := 42) dual_wheel_1080_41 dual_wheel_1121_42
private theorem dual_wheel_997_166 : block (wheelOk dualG dualD face inc) 997 166 = true :=
  block_join (lo := 997) (a := 83) (b := 83) dual_wheel_997_83 dual_wheel_1080_83
private theorem dual_wheel_1163_20 : block (wheelOk dualG dualD face inc) 1163 20 = true := by decide +kernel
private theorem dual_wheel_1183_21 : block (wheelOk dualG dualD face inc) 1183 21 = true := by decide +kernel
private theorem dual_wheel_1163_41 : block (wheelOk dualG dualD face inc) 1163 41 = true :=
  block_join (lo := 1163) (a := 20) (b := 21) dual_wheel_1163_20 dual_wheel_1183_21
private theorem dual_wheel_1204_21 : block (wheelOk dualG dualD face inc) 1204 21 = true := by decide +kernel
private theorem dual_wheel_1225_21 : block (wheelOk dualG dualD face inc) 1225 21 = true := by decide +kernel
private theorem dual_wheel_1204_42 : block (wheelOk dualG dualD face inc) 1204 42 = true :=
  block_join (lo := 1204) (a := 21) (b := 21) dual_wheel_1204_21 dual_wheel_1225_21
private theorem dual_wheel_1163_83 : block (wheelOk dualG dualD face inc) 1163 83 = true :=
  block_join (lo := 1163) (a := 41) (b := 42) dual_wheel_1163_41 dual_wheel_1204_42
private theorem dual_wheel_1246_21 : block (wheelOk dualG dualD face inc) 1246 21 = true := by decide +kernel
private theorem dual_wheel_1267_21 : block (wheelOk dualG dualD face inc) 1267 21 = true := by decide +kernel
private theorem dual_wheel_1246_42 : block (wheelOk dualG dualD face inc) 1246 42 = true :=
  block_join (lo := 1246) (a := 21) (b := 21) dual_wheel_1246_21 dual_wheel_1267_21
private theorem dual_wheel_1288_21 : block (wheelOk dualG dualD face inc) 1288 21 = true := by decide +kernel
private theorem dual_wheel_1309_21 : block (wheelOk dualG dualD face inc) 1309 21 = true := by decide +kernel
private theorem dual_wheel_1288_42 : block (wheelOk dualG dualD face inc) 1288 42 = true :=
  block_join (lo := 1288) (a := 21) (b := 21) dual_wheel_1288_21 dual_wheel_1309_21
private theorem dual_wheel_1246_84 : block (wheelOk dualG dualD face inc) 1246 84 = true :=
  block_join (lo := 1246) (a := 42) (b := 42) dual_wheel_1246_42 dual_wheel_1288_42
private theorem dual_wheel_1163_167 : block (wheelOk dualG dualD face inc) 1163 167 = true :=
  block_join (lo := 1163) (a := 83) (b := 84) dual_wheel_1163_83 dual_wheel_1246_84
private theorem dual_wheel_997_333 : block (wheelOk dualG dualD face inc) 997 333 = true :=
  block_join (lo := 997) (a := 166) (b := 167) dual_wheel_997_166 dual_wheel_1163_167
private theorem dual_wheel_665_665 : block (wheelOk dualG dualD face inc) 665 665 = true :=
  block_join (lo := 665) (a := 332) (b := 333) dual_wheel_665_332 dual_wheel_997_333
private theorem dual_wheel_0_1330 : block (wheelOk dualG dualD face inc) 0 1330 = true :=
  block_join (lo := 0) (a := 665) (b := 665) dual_wheel_0_665 dual_wheel_665_665
private theorem dual_wheel_1330_20 : block (wheelOk dualG dualD face inc) 1330 20 = true := by decide +kernel
private theorem dual_wheel_1350_21 : block (wheelOk dualG dualD face inc) 1350 21 = true := by decide +kernel
private theorem dual_wheel_1330_41 : block (wheelOk dualG dualD face inc) 1330 41 = true :=
  block_join (lo := 1330) (a := 20) (b := 21) dual_wheel_1330_20 dual_wheel_1350_21
private theorem dual_wheel_1371_21 : block (wheelOk dualG dualD face inc) 1371 21 = true := by decide +kernel
private theorem dual_wheel_1392_21 : block (wheelOk dualG dualD face inc) 1392 21 = true := by decide +kernel
private theorem dual_wheel_1371_42 : block (wheelOk dualG dualD face inc) 1371 42 = true :=
  block_join (lo := 1371) (a := 21) (b := 21) dual_wheel_1371_21 dual_wheel_1392_21
private theorem dual_wheel_1330_83 : block (wheelOk dualG dualD face inc) 1330 83 = true :=
  block_join (lo := 1330) (a := 41) (b := 42) dual_wheel_1330_41 dual_wheel_1371_42
private theorem dual_wheel_1413_20 : block (wheelOk dualG dualD face inc) 1413 20 = true := by decide +kernel
private theorem dual_wheel_1433_21 : block (wheelOk dualG dualD face inc) 1433 21 = true := by decide +kernel
private theorem dual_wheel_1413_41 : block (wheelOk dualG dualD face inc) 1413 41 = true :=
  block_join (lo := 1413) (a := 20) (b := 21) dual_wheel_1413_20 dual_wheel_1433_21
private theorem dual_wheel_1454_21 : block (wheelOk dualG dualD face inc) 1454 21 = true := by decide +kernel
private theorem dual_wheel_1475_21 : block (wheelOk dualG dualD face inc) 1475 21 = true := by decide +kernel
private theorem dual_wheel_1454_42 : block (wheelOk dualG dualD face inc) 1454 42 = true :=
  block_join (lo := 1454) (a := 21) (b := 21) dual_wheel_1454_21 dual_wheel_1475_21
private theorem dual_wheel_1413_83 : block (wheelOk dualG dualD face inc) 1413 83 = true :=
  block_join (lo := 1413) (a := 41) (b := 42) dual_wheel_1413_41 dual_wheel_1454_42
private theorem dual_wheel_1330_166 : block (wheelOk dualG dualD face inc) 1330 166 = true :=
  block_join (lo := 1330) (a := 83) (b := 83) dual_wheel_1330_83 dual_wheel_1413_83
private theorem dual_wheel_1496_20 : block (wheelOk dualG dualD face inc) 1496 20 = true := by decide +kernel
private theorem dual_wheel_1516_21 : block (wheelOk dualG dualD face inc) 1516 21 = true := by decide +kernel
private theorem dual_wheel_1496_41 : block (wheelOk dualG dualD face inc) 1496 41 = true :=
  block_join (lo := 1496) (a := 20) (b := 21) dual_wheel_1496_20 dual_wheel_1516_21
private theorem dual_wheel_1537_21 : block (wheelOk dualG dualD face inc) 1537 21 = true := by decide +kernel
private theorem dual_wheel_1558_21 : block (wheelOk dualG dualD face inc) 1558 21 = true := by decide +kernel
private theorem dual_wheel_1537_42 : block (wheelOk dualG dualD face inc) 1537 42 = true :=
  block_join (lo := 1537) (a := 21) (b := 21) dual_wheel_1537_21 dual_wheel_1558_21
private theorem dual_wheel_1496_83 : block (wheelOk dualG dualD face inc) 1496 83 = true :=
  block_join (lo := 1496) (a := 41) (b := 42) dual_wheel_1496_41 dual_wheel_1537_42
private theorem dual_wheel_1579_20 : block (wheelOk dualG dualD face inc) 1579 20 = true := by decide +kernel
private theorem dual_wheel_1599_21 : block (wheelOk dualG dualD face inc) 1599 21 = true := by decide +kernel
private theorem dual_wheel_1579_41 : block (wheelOk dualG dualD face inc) 1579 41 = true :=
  block_join (lo := 1579) (a := 20) (b := 21) dual_wheel_1579_20 dual_wheel_1599_21
private theorem dual_wheel_1620_21 : block (wheelOk dualG dualD face inc) 1620 21 = true := by decide +kernel
private theorem dual_wheel_1641_21 : block (wheelOk dualG dualD face inc) 1641 21 = true := by decide +kernel
private theorem dual_wheel_1620_42 : block (wheelOk dualG dualD face inc) 1620 42 = true :=
  block_join (lo := 1620) (a := 21) (b := 21) dual_wheel_1620_21 dual_wheel_1641_21
private theorem dual_wheel_1579_83 : block (wheelOk dualG dualD face inc) 1579 83 = true :=
  block_join (lo := 1579) (a := 41) (b := 42) dual_wheel_1579_41 dual_wheel_1620_42
private theorem dual_wheel_1496_166 : block (wheelOk dualG dualD face inc) 1496 166 = true :=
  block_join (lo := 1496) (a := 83) (b := 83) dual_wheel_1496_83 dual_wheel_1579_83
private theorem dual_wheel_1330_332 : block (wheelOk dualG dualD face inc) 1330 332 = true :=
  block_join (lo := 1330) (a := 166) (b := 166) dual_wheel_1330_166 dual_wheel_1496_166
private theorem dual_wheel_1662_20 : block (wheelOk dualG dualD face inc) 1662 20 = true := by decide +kernel
private theorem dual_wheel_1682_21 : block (wheelOk dualG dualD face inc) 1682 21 = true := by decide +kernel
private theorem dual_wheel_1662_41 : block (wheelOk dualG dualD face inc) 1662 41 = true :=
  block_join (lo := 1662) (a := 20) (b := 21) dual_wheel_1662_20 dual_wheel_1682_21
private theorem dual_wheel_1703_21 : block (wheelOk dualG dualD face inc) 1703 21 = true := by decide +kernel
private theorem dual_wheel_1724_21 : block (wheelOk dualG dualD face inc) 1724 21 = true := by decide +kernel
private theorem dual_wheel_1703_42 : block (wheelOk dualG dualD face inc) 1703 42 = true :=
  block_join (lo := 1703) (a := 21) (b := 21) dual_wheel_1703_21 dual_wheel_1724_21
private theorem dual_wheel_1662_83 : block (wheelOk dualG dualD face inc) 1662 83 = true :=
  block_join (lo := 1662) (a := 41) (b := 42) dual_wheel_1662_41 dual_wheel_1703_42
private theorem dual_wheel_1745_20 : block (wheelOk dualG dualD face inc) 1745 20 = true := by decide +kernel
private theorem dual_wheel_1765_21 : block (wheelOk dualG dualD face inc) 1765 21 = true := by decide +kernel
private theorem dual_wheel_1745_41 : block (wheelOk dualG dualD face inc) 1745 41 = true :=
  block_join (lo := 1745) (a := 20) (b := 21) dual_wheel_1745_20 dual_wheel_1765_21
private theorem dual_wheel_1786_21 : block (wheelOk dualG dualD face inc) 1786 21 = true := by decide +kernel
private theorem dual_wheel_1807_21 : block (wheelOk dualG dualD face inc) 1807 21 = true := by decide +kernel
private theorem dual_wheel_1786_42 : block (wheelOk dualG dualD face inc) 1786 42 = true :=
  block_join (lo := 1786) (a := 21) (b := 21) dual_wheel_1786_21 dual_wheel_1807_21
private theorem dual_wheel_1745_83 : block (wheelOk dualG dualD face inc) 1745 83 = true :=
  block_join (lo := 1745) (a := 41) (b := 42) dual_wheel_1745_41 dual_wheel_1786_42
private theorem dual_wheel_1662_166 : block (wheelOk dualG dualD face inc) 1662 166 = true :=
  block_join (lo := 1662) (a := 83) (b := 83) dual_wheel_1662_83 dual_wheel_1745_83
private theorem dual_wheel_1828_20 : block (wheelOk dualG dualD face inc) 1828 20 = true := by decide +kernel
private theorem dual_wheel_1848_21 : block (wheelOk dualG dualD face inc) 1848 21 = true := by decide +kernel
private theorem dual_wheel_1828_41 : block (wheelOk dualG dualD face inc) 1828 41 = true :=
  block_join (lo := 1828) (a := 20) (b := 21) dual_wheel_1828_20 dual_wheel_1848_21
private theorem dual_wheel_1869_21 : block (wheelOk dualG dualD face inc) 1869 21 = true := by decide +kernel
private theorem dual_wheel_1890_21 : block (wheelOk dualG dualD face inc) 1890 21 = true := by decide +kernel
private theorem dual_wheel_1869_42 : block (wheelOk dualG dualD face inc) 1869 42 = true :=
  block_join (lo := 1869) (a := 21) (b := 21) dual_wheel_1869_21 dual_wheel_1890_21
private theorem dual_wheel_1828_83 : block (wheelOk dualG dualD face inc) 1828 83 = true :=
  block_join (lo := 1828) (a := 41) (b := 42) dual_wheel_1828_41 dual_wheel_1869_42
private theorem dual_wheel_1911_21 : block (wheelOk dualG dualD face inc) 1911 21 = true := by decide +kernel
private theorem dual_wheel_1932_21 : block (wheelOk dualG dualD face inc) 1932 21 = true := by decide +kernel
private theorem dual_wheel_1911_42 : block (wheelOk dualG dualD face inc) 1911 42 = true :=
  block_join (lo := 1911) (a := 21) (b := 21) dual_wheel_1911_21 dual_wheel_1932_21
private theorem dual_wheel_1953_21 : block (wheelOk dualG dualD face inc) 1953 21 = true := by decide +kernel
private theorem dual_wheel_1974_21 : block (wheelOk dualG dualD face inc) 1974 21 = true := by decide +kernel
private theorem dual_wheel_1953_42 : block (wheelOk dualG dualD face inc) 1953 42 = true :=
  block_join (lo := 1953) (a := 21) (b := 21) dual_wheel_1953_21 dual_wheel_1974_21
private theorem dual_wheel_1911_84 : block (wheelOk dualG dualD face inc) 1911 84 = true :=
  block_join (lo := 1911) (a := 42) (b := 42) dual_wheel_1911_42 dual_wheel_1953_42
private theorem dual_wheel_1828_167 : block (wheelOk dualG dualD face inc) 1828 167 = true :=
  block_join (lo := 1828) (a := 83) (b := 84) dual_wheel_1828_83 dual_wheel_1911_84
private theorem dual_wheel_1662_333 : block (wheelOk dualG dualD face inc) 1662 333 = true :=
  block_join (lo := 1662) (a := 166) (b := 167) dual_wheel_1662_166 dual_wheel_1828_167
private theorem dual_wheel_1330_665 : block (wheelOk dualG dualD face inc) 1330 665 = true :=
  block_join (lo := 1330) (a := 332) (b := 333) dual_wheel_1330_332 dual_wheel_1662_333
private theorem dual_wheel_1995_20 : block (wheelOk dualG dualD face inc) 1995 20 = true := by decide +kernel
private theorem dual_wheel_2015_21 : block (wheelOk dualG dualD face inc) 2015 21 = true := by decide +kernel
private theorem dual_wheel_1995_41 : block (wheelOk dualG dualD face inc) 1995 41 = true :=
  block_join (lo := 1995) (a := 20) (b := 21) dual_wheel_1995_20 dual_wheel_2015_21
private theorem dual_wheel_2036_21 : block (wheelOk dualG dualD face inc) 2036 21 = true := by decide +kernel
private theorem dual_wheel_2057_21 : block (wheelOk dualG dualD face inc) 2057 21 = true := by decide +kernel
private theorem dual_wheel_2036_42 : block (wheelOk dualG dualD face inc) 2036 42 = true :=
  block_join (lo := 2036) (a := 21) (b := 21) dual_wheel_2036_21 dual_wheel_2057_21
private theorem dual_wheel_1995_83 : block (wheelOk dualG dualD face inc) 1995 83 = true :=
  block_join (lo := 1995) (a := 41) (b := 42) dual_wheel_1995_41 dual_wheel_2036_42
private theorem dual_wheel_2078_20 : block (wheelOk dualG dualD face inc) 2078 20 = true := by decide +kernel
private theorem dual_wheel_2098_21 : block (wheelOk dualG dualD face inc) 2098 21 = true := by decide +kernel
private theorem dual_wheel_2078_41 : block (wheelOk dualG dualD face inc) 2078 41 = true :=
  block_join (lo := 2078) (a := 20) (b := 21) dual_wheel_2078_20 dual_wheel_2098_21
private theorem dual_wheel_2119_21 : block (wheelOk dualG dualD face inc) 2119 21 = true := by decide +kernel
private theorem dual_wheel_2140_21 : block (wheelOk dualG dualD face inc) 2140 21 = true := by decide +kernel
private theorem dual_wheel_2119_42 : block (wheelOk dualG dualD face inc) 2119 42 = true :=
  block_join (lo := 2119) (a := 21) (b := 21) dual_wheel_2119_21 dual_wheel_2140_21
private theorem dual_wheel_2078_83 : block (wheelOk dualG dualD face inc) 2078 83 = true :=
  block_join (lo := 2078) (a := 41) (b := 42) dual_wheel_2078_41 dual_wheel_2119_42
private theorem dual_wheel_1995_166 : block (wheelOk dualG dualD face inc) 1995 166 = true :=
  block_join (lo := 1995) (a := 83) (b := 83) dual_wheel_1995_83 dual_wheel_2078_83
private theorem dual_wheel_2161_20 : block (wheelOk dualG dualD face inc) 2161 20 = true := by decide +kernel
private theorem dual_wheel_2181_21 : block (wheelOk dualG dualD face inc) 2181 21 = true := by decide +kernel
private theorem dual_wheel_2161_41 : block (wheelOk dualG dualD face inc) 2161 41 = true :=
  block_join (lo := 2161) (a := 20) (b := 21) dual_wheel_2161_20 dual_wheel_2181_21
private theorem dual_wheel_2202_21 : block (wheelOk dualG dualD face inc) 2202 21 = true := by decide +kernel
private theorem dual_wheel_2223_21 : block (wheelOk dualG dualD face inc) 2223 21 = true := by decide +kernel
private theorem dual_wheel_2202_42 : block (wheelOk dualG dualD face inc) 2202 42 = true :=
  block_join (lo := 2202) (a := 21) (b := 21) dual_wheel_2202_21 dual_wheel_2223_21
private theorem dual_wheel_2161_83 : block (wheelOk dualG dualD face inc) 2161 83 = true :=
  block_join (lo := 2161) (a := 41) (b := 42) dual_wheel_2161_41 dual_wheel_2202_42
private theorem dual_wheel_2244_20 : block (wheelOk dualG dualD face inc) 2244 20 = true := by decide +kernel
private theorem dual_wheel_2264_21 : block (wheelOk dualG dualD face inc) 2264 21 = true := by decide +kernel
private theorem dual_wheel_2244_41 : block (wheelOk dualG dualD face inc) 2244 41 = true :=
  block_join (lo := 2244) (a := 20) (b := 21) dual_wheel_2244_20 dual_wheel_2264_21
private theorem dual_wheel_2285_21 : block (wheelOk dualG dualD face inc) 2285 21 = true := by decide +kernel
private theorem dual_wheel_2306_21 : block (wheelOk dualG dualD face inc) 2306 21 = true := by decide +kernel
private theorem dual_wheel_2285_42 : block (wheelOk dualG dualD face inc) 2285 42 = true :=
  block_join (lo := 2285) (a := 21) (b := 21) dual_wheel_2285_21 dual_wheel_2306_21
private theorem dual_wheel_2244_83 : block (wheelOk dualG dualD face inc) 2244 83 = true :=
  block_join (lo := 2244) (a := 41) (b := 42) dual_wheel_2244_41 dual_wheel_2285_42
private theorem dual_wheel_2161_166 : block (wheelOk dualG dualD face inc) 2161 166 = true :=
  block_join (lo := 2161) (a := 83) (b := 83) dual_wheel_2161_83 dual_wheel_2244_83
private theorem dual_wheel_1995_332 : block (wheelOk dualG dualD face inc) 1995 332 = true :=
  block_join (lo := 1995) (a := 166) (b := 166) dual_wheel_1995_166 dual_wheel_2161_166
private theorem dual_wheel_2327_20 : block (wheelOk dualG dualD face inc) 2327 20 = true := by decide +kernel
private theorem dual_wheel_2347_21 : block (wheelOk dualG dualD face inc) 2347 21 = true := by decide +kernel
private theorem dual_wheel_2327_41 : block (wheelOk dualG dualD face inc) 2327 41 = true :=
  block_join (lo := 2327) (a := 20) (b := 21) dual_wheel_2327_20 dual_wheel_2347_21
private theorem dual_wheel_2368_21 : block (wheelOk dualG dualD face inc) 2368 21 = true := by decide +kernel
private theorem dual_wheel_2389_21 : block (wheelOk dualG dualD face inc) 2389 21 = true := by decide +kernel
private theorem dual_wheel_2368_42 : block (wheelOk dualG dualD face inc) 2368 42 = true :=
  block_join (lo := 2368) (a := 21) (b := 21) dual_wheel_2368_21 dual_wheel_2389_21
private theorem dual_wheel_2327_83 : block (wheelOk dualG dualD face inc) 2327 83 = true :=
  block_join (lo := 2327) (a := 41) (b := 42) dual_wheel_2327_41 dual_wheel_2368_42
private theorem dual_wheel_2410_20 : block (wheelOk dualG dualD face inc) 2410 20 = true := by decide +kernel
private theorem dual_wheel_2430_21 : block (wheelOk dualG dualD face inc) 2430 21 = true := by decide +kernel
private theorem dual_wheel_2410_41 : block (wheelOk dualG dualD face inc) 2410 41 = true :=
  block_join (lo := 2410) (a := 20) (b := 21) dual_wheel_2410_20 dual_wheel_2430_21
private theorem dual_wheel_2451_21 : block (wheelOk dualG dualD face inc) 2451 21 = true := by decide +kernel
private theorem dual_wheel_2472_21 : block (wheelOk dualG dualD face inc) 2472 21 = true := by decide +kernel
private theorem dual_wheel_2451_42 : block (wheelOk dualG dualD face inc) 2451 42 = true :=
  block_join (lo := 2451) (a := 21) (b := 21) dual_wheel_2451_21 dual_wheel_2472_21
private theorem dual_wheel_2410_83 : block (wheelOk dualG dualD face inc) 2410 83 = true :=
  block_join (lo := 2410) (a := 41) (b := 42) dual_wheel_2410_41 dual_wheel_2451_42
private theorem dual_wheel_2327_166 : block (wheelOk dualG dualD face inc) 2327 166 = true :=
  block_join (lo := 2327) (a := 83) (b := 83) dual_wheel_2327_83 dual_wheel_2410_83
private theorem dual_wheel_2493_20 : block (wheelOk dualG dualD face inc) 2493 20 = true := by decide +kernel
private theorem dual_wheel_2513_21 : block (wheelOk dualG dualD face inc) 2513 21 = true := by decide +kernel
private theorem dual_wheel_2493_41 : block (wheelOk dualG dualD face inc) 2493 41 = true :=
  block_join (lo := 2493) (a := 20) (b := 21) dual_wheel_2493_20 dual_wheel_2513_21
private theorem dual_wheel_2534_21 : block (wheelOk dualG dualD face inc) 2534 21 = true := by decide +kernel
private theorem dual_wheel_2555_21 : block (wheelOk dualG dualD face inc) 2555 21 = true := by decide +kernel
private theorem dual_wheel_2534_42 : block (wheelOk dualG dualD face inc) 2534 42 = true :=
  block_join (lo := 2534) (a := 21) (b := 21) dual_wheel_2534_21 dual_wheel_2555_21
private theorem dual_wheel_2493_83 : block (wheelOk dualG dualD face inc) 2493 83 = true :=
  block_join (lo := 2493) (a := 41) (b := 42) dual_wheel_2493_41 dual_wheel_2534_42
private theorem dual_wheel_2576_21 : block (wheelOk dualG dualD face inc) 2576 21 = true := by decide +kernel
private theorem dual_wheel_2597_21 : block (wheelOk dualG dualD face inc) 2597 21 = true := by decide +kernel
private theorem dual_wheel_2576_42 : block (wheelOk dualG dualD face inc) 2576 42 = true :=
  block_join (lo := 2576) (a := 21) (b := 21) dual_wheel_2576_21 dual_wheel_2597_21
private theorem dual_wheel_2618_21 : block (wheelOk dualG dualD face inc) 2618 21 = true := by decide +kernel
private theorem dual_wheel_2639_21 : block (wheelOk dualG dualD face inc) 2639 21 = true := by decide +kernel
private theorem dual_wheel_2618_42 : block (wheelOk dualG dualD face inc) 2618 42 = true :=
  block_join (lo := 2618) (a := 21) (b := 21) dual_wheel_2618_21 dual_wheel_2639_21
private theorem dual_wheel_2576_84 : block (wheelOk dualG dualD face inc) 2576 84 = true :=
  block_join (lo := 2576) (a := 42) (b := 42) dual_wheel_2576_42 dual_wheel_2618_42
private theorem dual_wheel_2493_167 : block (wheelOk dualG dualD face inc) 2493 167 = true :=
  block_join (lo := 2493) (a := 83) (b := 84) dual_wheel_2493_83 dual_wheel_2576_84
private theorem dual_wheel_2327_333 : block (wheelOk dualG dualD face inc) 2327 333 = true :=
  block_join (lo := 2327) (a := 166) (b := 167) dual_wheel_2327_166 dual_wheel_2493_167
private theorem dual_wheel_1995_665 : block (wheelOk dualG dualD face inc) 1995 665 = true :=
  block_join (lo := 1995) (a := 332) (b := 333) dual_wheel_1995_332 dual_wheel_2327_333
private theorem dual_wheel_1330_1330 : block (wheelOk dualG dualD face inc) 1330 1330 = true :=
  block_join (lo := 1330) (a := 665) (b := 665) dual_wheel_1330_665 dual_wheel_1995_665
private theorem dual_wheel_0_2660 : block (wheelOk dualG dualD face inc) 0 2660 = true :=
  block_join (lo := 0) (a := 1330) (b := 1330) dual_wheel_0_1330 dual_wheel_1330_1330
private theorem dual_wheel_2660_20 : block (wheelOk dualG dualD face inc) 2660 20 = true := by decide +kernel
private theorem dual_wheel_2680_21 : block (wheelOk dualG dualD face inc) 2680 21 = true := by decide +kernel
private theorem dual_wheel_2660_41 : block (wheelOk dualG dualD face inc) 2660 41 = true :=
  block_join (lo := 2660) (a := 20) (b := 21) dual_wheel_2660_20 dual_wheel_2680_21
private theorem dual_wheel_2701_21 : block (wheelOk dualG dualD face inc) 2701 21 = true := by decide +kernel
private theorem dual_wheel_2722_21 : block (wheelOk dualG dualD face inc) 2722 21 = true := by decide +kernel
private theorem dual_wheel_2701_42 : block (wheelOk dualG dualD face inc) 2701 42 = true :=
  block_join (lo := 2701) (a := 21) (b := 21) dual_wheel_2701_21 dual_wheel_2722_21
private theorem dual_wheel_2660_83 : block (wheelOk dualG dualD face inc) 2660 83 = true :=
  block_join (lo := 2660) (a := 41) (b := 42) dual_wheel_2660_41 dual_wheel_2701_42
private theorem dual_wheel_2743_20 : block (wheelOk dualG dualD face inc) 2743 20 = true := by decide +kernel
private theorem dual_wheel_2763_21 : block (wheelOk dualG dualD face inc) 2763 21 = true := by decide +kernel
private theorem dual_wheel_2743_41 : block (wheelOk dualG dualD face inc) 2743 41 = true :=
  block_join (lo := 2743) (a := 20) (b := 21) dual_wheel_2743_20 dual_wheel_2763_21
private theorem dual_wheel_2784_21 : block (wheelOk dualG dualD face inc) 2784 21 = true := by decide +kernel
private theorem dual_wheel_2805_21 : block (wheelOk dualG dualD face inc) 2805 21 = true := by decide +kernel
private theorem dual_wheel_2784_42 : block (wheelOk dualG dualD face inc) 2784 42 = true :=
  block_join (lo := 2784) (a := 21) (b := 21) dual_wheel_2784_21 dual_wheel_2805_21
private theorem dual_wheel_2743_83 : block (wheelOk dualG dualD face inc) 2743 83 = true :=
  block_join (lo := 2743) (a := 41) (b := 42) dual_wheel_2743_41 dual_wheel_2784_42
private theorem dual_wheel_2660_166 : block (wheelOk dualG dualD face inc) 2660 166 = true :=
  block_join (lo := 2660) (a := 83) (b := 83) dual_wheel_2660_83 dual_wheel_2743_83
private theorem dual_wheel_2826_20 : block (wheelOk dualG dualD face inc) 2826 20 = true := by decide +kernel
private theorem dual_wheel_2846_21 : block (wheelOk dualG dualD face inc) 2846 21 = true := by decide +kernel
private theorem dual_wheel_2826_41 : block (wheelOk dualG dualD face inc) 2826 41 = true :=
  block_join (lo := 2826) (a := 20) (b := 21) dual_wheel_2826_20 dual_wheel_2846_21
private theorem dual_wheel_2867_21 : block (wheelOk dualG dualD face inc) 2867 21 = true := by decide +kernel
private theorem dual_wheel_2888_21 : block (wheelOk dualG dualD face inc) 2888 21 = true := by decide +kernel
private theorem dual_wheel_2867_42 : block (wheelOk dualG dualD face inc) 2867 42 = true :=
  block_join (lo := 2867) (a := 21) (b := 21) dual_wheel_2867_21 dual_wheel_2888_21
private theorem dual_wheel_2826_83 : block (wheelOk dualG dualD face inc) 2826 83 = true :=
  block_join (lo := 2826) (a := 41) (b := 42) dual_wheel_2826_41 dual_wheel_2867_42
private theorem dual_wheel_2909_20 : block (wheelOk dualG dualD face inc) 2909 20 = true := by decide +kernel
private theorem dual_wheel_2929_21 : block (wheelOk dualG dualD face inc) 2929 21 = true := by decide +kernel
private theorem dual_wheel_2909_41 : block (wheelOk dualG dualD face inc) 2909 41 = true :=
  block_join (lo := 2909) (a := 20) (b := 21) dual_wheel_2909_20 dual_wheel_2929_21
private theorem dual_wheel_2950_21 : block (wheelOk dualG dualD face inc) 2950 21 = true := by decide +kernel
private theorem dual_wheel_2971_21 : block (wheelOk dualG dualD face inc) 2971 21 = true := by decide +kernel
private theorem dual_wheel_2950_42 : block (wheelOk dualG dualD face inc) 2950 42 = true :=
  block_join (lo := 2950) (a := 21) (b := 21) dual_wheel_2950_21 dual_wheel_2971_21
private theorem dual_wheel_2909_83 : block (wheelOk dualG dualD face inc) 2909 83 = true :=
  block_join (lo := 2909) (a := 41) (b := 42) dual_wheel_2909_41 dual_wheel_2950_42
private theorem dual_wheel_2826_166 : block (wheelOk dualG dualD face inc) 2826 166 = true :=
  block_join (lo := 2826) (a := 83) (b := 83) dual_wheel_2826_83 dual_wheel_2909_83
private theorem dual_wheel_2660_332 : block (wheelOk dualG dualD face inc) 2660 332 = true :=
  block_join (lo := 2660) (a := 166) (b := 166) dual_wheel_2660_166 dual_wheel_2826_166
private theorem dual_wheel_2992_20 : block (wheelOk dualG dualD face inc) 2992 20 = true := by decide +kernel
private theorem dual_wheel_3012_21 : block (wheelOk dualG dualD face inc) 3012 21 = true := by decide +kernel
private theorem dual_wheel_2992_41 : block (wheelOk dualG dualD face inc) 2992 41 = true :=
  block_join (lo := 2992) (a := 20) (b := 21) dual_wheel_2992_20 dual_wheel_3012_21
private theorem dual_wheel_3033_21 : block (wheelOk dualG dualD face inc) 3033 21 = true := by decide +kernel
private theorem dual_wheel_3054_21 : block (wheelOk dualG dualD face inc) 3054 21 = true := by decide +kernel
private theorem dual_wheel_3033_42 : block (wheelOk dualG dualD face inc) 3033 42 = true :=
  block_join (lo := 3033) (a := 21) (b := 21) dual_wheel_3033_21 dual_wheel_3054_21
private theorem dual_wheel_2992_83 : block (wheelOk dualG dualD face inc) 2992 83 = true :=
  block_join (lo := 2992) (a := 41) (b := 42) dual_wheel_2992_41 dual_wheel_3033_42
private theorem dual_wheel_3075_20 : block (wheelOk dualG dualD face inc) 3075 20 = true := by decide +kernel
private theorem dual_wheel_3095_21 : block (wheelOk dualG dualD face inc) 3095 21 = true := by decide +kernel
private theorem dual_wheel_3075_41 : block (wheelOk dualG dualD face inc) 3075 41 = true :=
  block_join (lo := 3075) (a := 20) (b := 21) dual_wheel_3075_20 dual_wheel_3095_21
private theorem dual_wheel_3116_21 : block (wheelOk dualG dualD face inc) 3116 21 = true := by decide +kernel
private theorem dual_wheel_3137_21 : block (wheelOk dualG dualD face inc) 3137 21 = true := by decide +kernel
private theorem dual_wheel_3116_42 : block (wheelOk dualG dualD face inc) 3116 42 = true :=
  block_join (lo := 3116) (a := 21) (b := 21) dual_wheel_3116_21 dual_wheel_3137_21
private theorem dual_wheel_3075_83 : block (wheelOk dualG dualD face inc) 3075 83 = true :=
  block_join (lo := 3075) (a := 41) (b := 42) dual_wheel_3075_41 dual_wheel_3116_42
private theorem dual_wheel_2992_166 : block (wheelOk dualG dualD face inc) 2992 166 = true :=
  block_join (lo := 2992) (a := 83) (b := 83) dual_wheel_2992_83 dual_wheel_3075_83
private theorem dual_wheel_3158_20 : block (wheelOk dualG dualD face inc) 3158 20 = true := by decide +kernel
private theorem dual_wheel_3178_21 : block (wheelOk dualG dualD face inc) 3178 21 = true := by decide +kernel
private theorem dual_wheel_3158_41 : block (wheelOk dualG dualD face inc) 3158 41 = true :=
  block_join (lo := 3158) (a := 20) (b := 21) dual_wheel_3158_20 dual_wheel_3178_21
private theorem dual_wheel_3199_21 : block (wheelOk dualG dualD face inc) 3199 21 = true := by decide +kernel
private theorem dual_wheel_3220_21 : block (wheelOk dualG dualD face inc) 3220 21 = true := by decide +kernel
private theorem dual_wheel_3199_42 : block (wheelOk dualG dualD face inc) 3199 42 = true :=
  block_join (lo := 3199) (a := 21) (b := 21) dual_wheel_3199_21 dual_wheel_3220_21
private theorem dual_wheel_3158_83 : block (wheelOk dualG dualD face inc) 3158 83 = true :=
  block_join (lo := 3158) (a := 41) (b := 42) dual_wheel_3158_41 dual_wheel_3199_42
private theorem dual_wheel_3241_21 : block (wheelOk dualG dualD face inc) 3241 21 = true := by decide +kernel
private theorem dual_wheel_3262_21 : block (wheelOk dualG dualD face inc) 3262 21 = true := by decide +kernel
private theorem dual_wheel_3241_42 : block (wheelOk dualG dualD face inc) 3241 42 = true :=
  block_join (lo := 3241) (a := 21) (b := 21) dual_wheel_3241_21 dual_wheel_3262_21
private theorem dual_wheel_3283_21 : block (wheelOk dualG dualD face inc) 3283 21 = true := by decide +kernel
private theorem dual_wheel_3304_21 : block (wheelOk dualG dualD face inc) 3304 21 = true := by decide +kernel
private theorem dual_wheel_3283_42 : block (wheelOk dualG dualD face inc) 3283 42 = true :=
  block_join (lo := 3283) (a := 21) (b := 21) dual_wheel_3283_21 dual_wheel_3304_21
private theorem dual_wheel_3241_84 : block (wheelOk dualG dualD face inc) 3241 84 = true :=
  block_join (lo := 3241) (a := 42) (b := 42) dual_wheel_3241_42 dual_wheel_3283_42
private theorem dual_wheel_3158_167 : block (wheelOk dualG dualD face inc) 3158 167 = true :=
  block_join (lo := 3158) (a := 83) (b := 84) dual_wheel_3158_83 dual_wheel_3241_84
private theorem dual_wheel_2992_333 : block (wheelOk dualG dualD face inc) 2992 333 = true :=
  block_join (lo := 2992) (a := 166) (b := 167) dual_wheel_2992_166 dual_wheel_3158_167
private theorem dual_wheel_2660_665 : block (wheelOk dualG dualD face inc) 2660 665 = true :=
  block_join (lo := 2660) (a := 332) (b := 333) dual_wheel_2660_332 dual_wheel_2992_333
private theorem dual_wheel_3325_20 : block (wheelOk dualG dualD face inc) 3325 20 = true := by decide +kernel
private theorem dual_wheel_3345_21 : block (wheelOk dualG dualD face inc) 3345 21 = true := by decide +kernel
private theorem dual_wheel_3325_41 : block (wheelOk dualG dualD face inc) 3325 41 = true :=
  block_join (lo := 3325) (a := 20) (b := 21) dual_wheel_3325_20 dual_wheel_3345_21
private theorem dual_wheel_3366_21 : block (wheelOk dualG dualD face inc) 3366 21 = true := by decide +kernel
private theorem dual_wheel_3387_21 : block (wheelOk dualG dualD face inc) 3387 21 = true := by decide +kernel
private theorem dual_wheel_3366_42 : block (wheelOk dualG dualD face inc) 3366 42 = true :=
  block_join (lo := 3366) (a := 21) (b := 21) dual_wheel_3366_21 dual_wheel_3387_21
private theorem dual_wheel_3325_83 : block (wheelOk dualG dualD face inc) 3325 83 = true :=
  block_join (lo := 3325) (a := 41) (b := 42) dual_wheel_3325_41 dual_wheel_3366_42
private theorem dual_wheel_3408_20 : block (wheelOk dualG dualD face inc) 3408 20 = true := by decide +kernel
private theorem dual_wheel_3428_21 : block (wheelOk dualG dualD face inc) 3428 21 = true := by decide +kernel
private theorem dual_wheel_3408_41 : block (wheelOk dualG dualD face inc) 3408 41 = true :=
  block_join (lo := 3408) (a := 20) (b := 21) dual_wheel_3408_20 dual_wheel_3428_21
private theorem dual_wheel_3449_21 : block (wheelOk dualG dualD face inc) 3449 21 = true := by decide +kernel
private theorem dual_wheel_3470_21 : block (wheelOk dualG dualD face inc) 3470 21 = true := by decide +kernel
private theorem dual_wheel_3449_42 : block (wheelOk dualG dualD face inc) 3449 42 = true :=
  block_join (lo := 3449) (a := 21) (b := 21) dual_wheel_3449_21 dual_wheel_3470_21
private theorem dual_wheel_3408_83 : block (wheelOk dualG dualD face inc) 3408 83 = true :=
  block_join (lo := 3408) (a := 41) (b := 42) dual_wheel_3408_41 dual_wheel_3449_42
private theorem dual_wheel_3325_166 : block (wheelOk dualG dualD face inc) 3325 166 = true :=
  block_join (lo := 3325) (a := 83) (b := 83) dual_wheel_3325_83 dual_wheel_3408_83
private theorem dual_wheel_3491_20 : block (wheelOk dualG dualD face inc) 3491 20 = true := by decide +kernel
private theorem dual_wheel_3511_21 : block (wheelOk dualG dualD face inc) 3511 21 = true := by decide +kernel
private theorem dual_wheel_3491_41 : block (wheelOk dualG dualD face inc) 3491 41 = true :=
  block_join (lo := 3491) (a := 20) (b := 21) dual_wheel_3491_20 dual_wheel_3511_21
private theorem dual_wheel_3532_21 : block (wheelOk dualG dualD face inc) 3532 21 = true := by decide +kernel
private theorem dual_wheel_3553_21 : block (wheelOk dualG dualD face inc) 3553 21 = true := by decide +kernel
private theorem dual_wheel_3532_42 : block (wheelOk dualG dualD face inc) 3532 42 = true :=
  block_join (lo := 3532) (a := 21) (b := 21) dual_wheel_3532_21 dual_wheel_3553_21
private theorem dual_wheel_3491_83 : block (wheelOk dualG dualD face inc) 3491 83 = true :=
  block_join (lo := 3491) (a := 41) (b := 42) dual_wheel_3491_41 dual_wheel_3532_42
private theorem dual_wheel_3574_20 : block (wheelOk dualG dualD face inc) 3574 20 = true := by decide +kernel
private theorem dual_wheel_3594_21 : block (wheelOk dualG dualD face inc) 3594 21 = true := by decide +kernel
private theorem dual_wheel_3574_41 : block (wheelOk dualG dualD face inc) 3574 41 = true :=
  block_join (lo := 3574) (a := 20) (b := 21) dual_wheel_3574_20 dual_wheel_3594_21
private theorem dual_wheel_3615_21 : block (wheelOk dualG dualD face inc) 3615 21 = true := by decide +kernel
private theorem dual_wheel_3636_21 : block (wheelOk dualG dualD face inc) 3636 21 = true := by decide +kernel
private theorem dual_wheel_3615_42 : block (wheelOk dualG dualD face inc) 3615 42 = true :=
  block_join (lo := 3615) (a := 21) (b := 21) dual_wheel_3615_21 dual_wheel_3636_21
private theorem dual_wheel_3574_83 : block (wheelOk dualG dualD face inc) 3574 83 = true :=
  block_join (lo := 3574) (a := 41) (b := 42) dual_wheel_3574_41 dual_wheel_3615_42
private theorem dual_wheel_3491_166 : block (wheelOk dualG dualD face inc) 3491 166 = true :=
  block_join (lo := 3491) (a := 83) (b := 83) dual_wheel_3491_83 dual_wheel_3574_83
private theorem dual_wheel_3325_332 : block (wheelOk dualG dualD face inc) 3325 332 = true :=
  block_join (lo := 3325) (a := 166) (b := 166) dual_wheel_3325_166 dual_wheel_3491_166
private theorem dual_wheel_3657_20 : block (wheelOk dualG dualD face inc) 3657 20 = true := by decide +kernel
private theorem dual_wheel_3677_21 : block (wheelOk dualG dualD face inc) 3677 21 = true := by decide +kernel
private theorem dual_wheel_3657_41 : block (wheelOk dualG dualD face inc) 3657 41 = true :=
  block_join (lo := 3657) (a := 20) (b := 21) dual_wheel_3657_20 dual_wheel_3677_21
private theorem dual_wheel_3698_21 : block (wheelOk dualG dualD face inc) 3698 21 = true := by decide +kernel
private theorem dual_wheel_3719_21 : block (wheelOk dualG dualD face inc) 3719 21 = true := by decide +kernel
private theorem dual_wheel_3698_42 : block (wheelOk dualG dualD face inc) 3698 42 = true :=
  block_join (lo := 3698) (a := 21) (b := 21) dual_wheel_3698_21 dual_wheel_3719_21
private theorem dual_wheel_3657_83 : block (wheelOk dualG dualD face inc) 3657 83 = true :=
  block_join (lo := 3657) (a := 41) (b := 42) dual_wheel_3657_41 dual_wheel_3698_42
private theorem dual_wheel_3740_20 : block (wheelOk dualG dualD face inc) 3740 20 = true := by decide +kernel
private theorem dual_wheel_3760_21 : block (wheelOk dualG dualD face inc) 3760 21 = true := by decide +kernel
private theorem dual_wheel_3740_41 : block (wheelOk dualG dualD face inc) 3740 41 = true :=
  block_join (lo := 3740) (a := 20) (b := 21) dual_wheel_3740_20 dual_wheel_3760_21
private theorem dual_wheel_3781_21 : block (wheelOk dualG dualD face inc) 3781 21 = true := by decide +kernel
private theorem dual_wheel_3802_21 : block (wheelOk dualG dualD face inc) 3802 21 = true := by decide +kernel
private theorem dual_wheel_3781_42 : block (wheelOk dualG dualD face inc) 3781 42 = true :=
  block_join (lo := 3781) (a := 21) (b := 21) dual_wheel_3781_21 dual_wheel_3802_21
private theorem dual_wheel_3740_83 : block (wheelOk dualG dualD face inc) 3740 83 = true :=
  block_join (lo := 3740) (a := 41) (b := 42) dual_wheel_3740_41 dual_wheel_3781_42
private theorem dual_wheel_3657_166 : block (wheelOk dualG dualD face inc) 3657 166 = true :=
  block_join (lo := 3657) (a := 83) (b := 83) dual_wheel_3657_83 dual_wheel_3740_83
private theorem dual_wheel_3823_20 : block (wheelOk dualG dualD face inc) 3823 20 = true := by decide +kernel
private theorem dual_wheel_3843_21 : block (wheelOk dualG dualD face inc) 3843 21 = true := by decide +kernel
private theorem dual_wheel_3823_41 : block (wheelOk dualG dualD face inc) 3823 41 = true :=
  block_join (lo := 3823) (a := 20) (b := 21) dual_wheel_3823_20 dual_wheel_3843_21
private theorem dual_wheel_3864_21 : block (wheelOk dualG dualD face inc) 3864 21 = true := by decide +kernel
private theorem dual_wheel_3885_21 : block (wheelOk dualG dualD face inc) 3885 21 = true := by decide +kernel
private theorem dual_wheel_3864_42 : block (wheelOk dualG dualD face inc) 3864 42 = true :=
  block_join (lo := 3864) (a := 21) (b := 21) dual_wheel_3864_21 dual_wheel_3885_21
private theorem dual_wheel_3823_83 : block (wheelOk dualG dualD face inc) 3823 83 = true :=
  block_join (lo := 3823) (a := 41) (b := 42) dual_wheel_3823_41 dual_wheel_3864_42
private theorem dual_wheel_3906_21 : block (wheelOk dualG dualD face inc) 3906 21 = true := by decide +kernel
private theorem dual_wheel_3927_21 : block (wheelOk dualG dualD face inc) 3927 21 = true := by decide +kernel
private theorem dual_wheel_3906_42 : block (wheelOk dualG dualD face inc) 3906 42 = true :=
  block_join (lo := 3906) (a := 21) (b := 21) dual_wheel_3906_21 dual_wheel_3927_21
private theorem dual_wheel_3948_21 : block (wheelOk dualG dualD face inc) 3948 21 = true := by decide +kernel
private theorem dual_wheel_3969_21 : block (wheelOk dualG dualD face inc) 3969 21 = true := by decide +kernel
private theorem dual_wheel_3948_42 : block (wheelOk dualG dualD face inc) 3948 42 = true :=
  block_join (lo := 3948) (a := 21) (b := 21) dual_wheel_3948_21 dual_wheel_3969_21
private theorem dual_wheel_3906_84 : block (wheelOk dualG dualD face inc) 3906 84 = true :=
  block_join (lo := 3906) (a := 42) (b := 42) dual_wheel_3906_42 dual_wheel_3948_42
private theorem dual_wheel_3823_167 : block (wheelOk dualG dualD face inc) 3823 167 = true :=
  block_join (lo := 3823) (a := 83) (b := 84) dual_wheel_3823_83 dual_wheel_3906_84
private theorem dual_wheel_3657_333 : block (wheelOk dualG dualD face inc) 3657 333 = true :=
  block_join (lo := 3657) (a := 166) (b := 167) dual_wheel_3657_166 dual_wheel_3823_167
private theorem dual_wheel_3325_665 : block (wheelOk dualG dualD face inc) 3325 665 = true :=
  block_join (lo := 3325) (a := 332) (b := 333) dual_wheel_3325_332 dual_wheel_3657_333
private theorem dual_wheel_2660_1330 : block (wheelOk dualG dualD face inc) 2660 1330 = true :=
  block_join (lo := 2660) (a := 665) (b := 665) dual_wheel_2660_665 dual_wheel_3325_665
private theorem dual_wheel_3990_20 : block (wheelOk dualG dualD face inc) 3990 20 = true := by decide +kernel
private theorem dual_wheel_4010_21 : block (wheelOk dualG dualD face inc) 4010 21 = true := by decide +kernel
private theorem dual_wheel_3990_41 : block (wheelOk dualG dualD face inc) 3990 41 = true :=
  block_join (lo := 3990) (a := 20) (b := 21) dual_wheel_3990_20 dual_wheel_4010_21
private theorem dual_wheel_4031_21 : block (wheelOk dualG dualD face inc) 4031 21 = true := by decide +kernel
private theorem dual_wheel_4052_21 : block (wheelOk dualG dualD face inc) 4052 21 = true := by decide +kernel
private theorem dual_wheel_4031_42 : block (wheelOk dualG dualD face inc) 4031 42 = true :=
  block_join (lo := 4031) (a := 21) (b := 21) dual_wheel_4031_21 dual_wheel_4052_21
private theorem dual_wheel_3990_83 : block (wheelOk dualG dualD face inc) 3990 83 = true :=
  block_join (lo := 3990) (a := 41) (b := 42) dual_wheel_3990_41 dual_wheel_4031_42
private theorem dual_wheel_4073_20 : block (wheelOk dualG dualD face inc) 4073 20 = true := by decide +kernel
private theorem dual_wheel_4093_21 : block (wheelOk dualG dualD face inc) 4093 21 = true := by decide +kernel
private theorem dual_wheel_4073_41 : block (wheelOk dualG dualD face inc) 4073 41 = true :=
  block_join (lo := 4073) (a := 20) (b := 21) dual_wheel_4073_20 dual_wheel_4093_21
private theorem dual_wheel_4114_21 : block (wheelOk dualG dualD face inc) 4114 21 = true := by decide +kernel
private theorem dual_wheel_4135_21 : block (wheelOk dualG dualD face inc) 4135 21 = true := by decide +kernel
private theorem dual_wheel_4114_42 : block (wheelOk dualG dualD face inc) 4114 42 = true :=
  block_join (lo := 4114) (a := 21) (b := 21) dual_wheel_4114_21 dual_wheel_4135_21
private theorem dual_wheel_4073_83 : block (wheelOk dualG dualD face inc) 4073 83 = true :=
  block_join (lo := 4073) (a := 41) (b := 42) dual_wheel_4073_41 dual_wheel_4114_42
private theorem dual_wheel_3990_166 : block (wheelOk dualG dualD face inc) 3990 166 = true :=
  block_join (lo := 3990) (a := 83) (b := 83) dual_wheel_3990_83 dual_wheel_4073_83
private theorem dual_wheel_4156_20 : block (wheelOk dualG dualD face inc) 4156 20 = true := by decide +kernel
private theorem dual_wheel_4176_21 : block (wheelOk dualG dualD face inc) 4176 21 = true := by decide +kernel
private theorem dual_wheel_4156_41 : block (wheelOk dualG dualD face inc) 4156 41 = true :=
  block_join (lo := 4156) (a := 20) (b := 21) dual_wheel_4156_20 dual_wheel_4176_21
private theorem dual_wheel_4197_21 : block (wheelOk dualG dualD face inc) 4197 21 = true := by decide +kernel
private theorem dual_wheel_4218_21 : block (wheelOk dualG dualD face inc) 4218 21 = true := by decide +kernel
private theorem dual_wheel_4197_42 : block (wheelOk dualG dualD face inc) 4197 42 = true :=
  block_join (lo := 4197) (a := 21) (b := 21) dual_wheel_4197_21 dual_wheel_4218_21
private theorem dual_wheel_4156_83 : block (wheelOk dualG dualD face inc) 4156 83 = true :=
  block_join (lo := 4156) (a := 41) (b := 42) dual_wheel_4156_41 dual_wheel_4197_42
private theorem dual_wheel_4239_20 : block (wheelOk dualG dualD face inc) 4239 20 = true := by decide +kernel
private theorem dual_wheel_4259_21 : block (wheelOk dualG dualD face inc) 4259 21 = true := by decide +kernel
private theorem dual_wheel_4239_41 : block (wheelOk dualG dualD face inc) 4239 41 = true :=
  block_join (lo := 4239) (a := 20) (b := 21) dual_wheel_4239_20 dual_wheel_4259_21
private theorem dual_wheel_4280_21 : block (wheelOk dualG dualD face inc) 4280 21 = true := by decide +kernel
private theorem dual_wheel_4301_21 : block (wheelOk dualG dualD face inc) 4301 21 = true := by decide +kernel
private theorem dual_wheel_4280_42 : block (wheelOk dualG dualD face inc) 4280 42 = true :=
  block_join (lo := 4280) (a := 21) (b := 21) dual_wheel_4280_21 dual_wheel_4301_21
private theorem dual_wheel_4239_83 : block (wheelOk dualG dualD face inc) 4239 83 = true :=
  block_join (lo := 4239) (a := 41) (b := 42) dual_wheel_4239_41 dual_wheel_4280_42
private theorem dual_wheel_4156_166 : block (wheelOk dualG dualD face inc) 4156 166 = true :=
  block_join (lo := 4156) (a := 83) (b := 83) dual_wheel_4156_83 dual_wheel_4239_83
private theorem dual_wheel_3990_332 : block (wheelOk dualG dualD face inc) 3990 332 = true :=
  block_join (lo := 3990) (a := 166) (b := 166) dual_wheel_3990_166 dual_wheel_4156_166
private theorem dual_wheel_4322_20 : block (wheelOk dualG dualD face inc) 4322 20 = true := by decide +kernel
private theorem dual_wheel_4342_21 : block (wheelOk dualG dualD face inc) 4342 21 = true := by decide +kernel
private theorem dual_wheel_4322_41 : block (wheelOk dualG dualD face inc) 4322 41 = true :=
  block_join (lo := 4322) (a := 20) (b := 21) dual_wheel_4322_20 dual_wheel_4342_21
private theorem dual_wheel_4363_21 : block (wheelOk dualG dualD face inc) 4363 21 = true := by decide +kernel
private theorem dual_wheel_4384_21 : block (wheelOk dualG dualD face inc) 4384 21 = true := by decide +kernel
private theorem dual_wheel_4363_42 : block (wheelOk dualG dualD face inc) 4363 42 = true :=
  block_join (lo := 4363) (a := 21) (b := 21) dual_wheel_4363_21 dual_wheel_4384_21
private theorem dual_wheel_4322_83 : block (wheelOk dualG dualD face inc) 4322 83 = true :=
  block_join (lo := 4322) (a := 41) (b := 42) dual_wheel_4322_41 dual_wheel_4363_42
private theorem dual_wheel_4405_20 : block (wheelOk dualG dualD face inc) 4405 20 = true := by decide +kernel
private theorem dual_wheel_4425_21 : block (wheelOk dualG dualD face inc) 4425 21 = true := by decide +kernel
private theorem dual_wheel_4405_41 : block (wheelOk dualG dualD face inc) 4405 41 = true :=
  block_join (lo := 4405) (a := 20) (b := 21) dual_wheel_4405_20 dual_wheel_4425_21
private theorem dual_wheel_4446_21 : block (wheelOk dualG dualD face inc) 4446 21 = true := by decide +kernel
private theorem dual_wheel_4467_21 : block (wheelOk dualG dualD face inc) 4467 21 = true := by decide +kernel
private theorem dual_wheel_4446_42 : block (wheelOk dualG dualD face inc) 4446 42 = true :=
  block_join (lo := 4446) (a := 21) (b := 21) dual_wheel_4446_21 dual_wheel_4467_21
private theorem dual_wheel_4405_83 : block (wheelOk dualG dualD face inc) 4405 83 = true :=
  block_join (lo := 4405) (a := 41) (b := 42) dual_wheel_4405_41 dual_wheel_4446_42
private theorem dual_wheel_4322_166 : block (wheelOk dualG dualD face inc) 4322 166 = true :=
  block_join (lo := 4322) (a := 83) (b := 83) dual_wheel_4322_83 dual_wheel_4405_83
private theorem dual_wheel_4488_20 : block (wheelOk dualG dualD face inc) 4488 20 = true := by decide +kernel
private theorem dual_wheel_4508_21 : block (wheelOk dualG dualD face inc) 4508 21 = true := by decide +kernel
private theorem dual_wheel_4488_41 : block (wheelOk dualG dualD face inc) 4488 41 = true :=
  block_join (lo := 4488) (a := 20) (b := 21) dual_wheel_4488_20 dual_wheel_4508_21
private theorem dual_wheel_4529_21 : block (wheelOk dualG dualD face inc) 4529 21 = true := by decide +kernel
private theorem dual_wheel_4550_21 : block (wheelOk dualG dualD face inc) 4550 21 = true := by decide +kernel
private theorem dual_wheel_4529_42 : block (wheelOk dualG dualD face inc) 4529 42 = true :=
  block_join (lo := 4529) (a := 21) (b := 21) dual_wheel_4529_21 dual_wheel_4550_21
private theorem dual_wheel_4488_83 : block (wheelOk dualG dualD face inc) 4488 83 = true :=
  block_join (lo := 4488) (a := 41) (b := 42) dual_wheel_4488_41 dual_wheel_4529_42
private theorem dual_wheel_4571_21 : block (wheelOk dualG dualD face inc) 4571 21 = true := by decide +kernel
private theorem dual_wheel_4592_21 : block (wheelOk dualG dualD face inc) 4592 21 = true := by decide +kernel
private theorem dual_wheel_4571_42 : block (wheelOk dualG dualD face inc) 4571 42 = true :=
  block_join (lo := 4571) (a := 21) (b := 21) dual_wheel_4571_21 dual_wheel_4592_21
private theorem dual_wheel_4613_21 : block (wheelOk dualG dualD face inc) 4613 21 = true := by decide +kernel
private theorem dual_wheel_4634_21 : block (wheelOk dualG dualD face inc) 4634 21 = true := by decide +kernel
private theorem dual_wheel_4613_42 : block (wheelOk dualG dualD face inc) 4613 42 = true :=
  block_join (lo := 4613) (a := 21) (b := 21) dual_wheel_4613_21 dual_wheel_4634_21
private theorem dual_wheel_4571_84 : block (wheelOk dualG dualD face inc) 4571 84 = true :=
  block_join (lo := 4571) (a := 42) (b := 42) dual_wheel_4571_42 dual_wheel_4613_42
private theorem dual_wheel_4488_167 : block (wheelOk dualG dualD face inc) 4488 167 = true :=
  block_join (lo := 4488) (a := 83) (b := 84) dual_wheel_4488_83 dual_wheel_4571_84
private theorem dual_wheel_4322_333 : block (wheelOk dualG dualD face inc) 4322 333 = true :=
  block_join (lo := 4322) (a := 166) (b := 167) dual_wheel_4322_166 dual_wheel_4488_167
private theorem dual_wheel_3990_665 : block (wheelOk dualG dualD face inc) 3990 665 = true :=
  block_join (lo := 3990) (a := 332) (b := 333) dual_wheel_3990_332 dual_wheel_4322_333
private theorem dual_wheel_4655_20 : block (wheelOk dualG dualD face inc) 4655 20 = true := by decide +kernel
private theorem dual_wheel_4675_21 : block (wheelOk dualG dualD face inc) 4675 21 = true := by decide +kernel
private theorem dual_wheel_4655_41 : block (wheelOk dualG dualD face inc) 4655 41 = true :=
  block_join (lo := 4655) (a := 20) (b := 21) dual_wheel_4655_20 dual_wheel_4675_21
private theorem dual_wheel_4696_21 : block (wheelOk dualG dualD face inc) 4696 21 = true := by decide +kernel
private theorem dual_wheel_4717_21 : block (wheelOk dualG dualD face inc) 4717 21 = true := by decide +kernel
private theorem dual_wheel_4696_42 : block (wheelOk dualG dualD face inc) 4696 42 = true :=
  block_join (lo := 4696) (a := 21) (b := 21) dual_wheel_4696_21 dual_wheel_4717_21
private theorem dual_wheel_4655_83 : block (wheelOk dualG dualD face inc) 4655 83 = true :=
  block_join (lo := 4655) (a := 41) (b := 42) dual_wheel_4655_41 dual_wheel_4696_42
private theorem dual_wheel_4738_20 : block (wheelOk dualG dualD face inc) 4738 20 = true := by decide +kernel
private theorem dual_wheel_4758_21 : block (wheelOk dualG dualD face inc) 4758 21 = true := by decide +kernel
private theorem dual_wheel_4738_41 : block (wheelOk dualG dualD face inc) 4738 41 = true :=
  block_join (lo := 4738) (a := 20) (b := 21) dual_wheel_4738_20 dual_wheel_4758_21
private theorem dual_wheel_4779_21 : block (wheelOk dualG dualD face inc) 4779 21 = true := by decide +kernel
private theorem dual_wheel_4800_21 : block (wheelOk dualG dualD face inc) 4800 21 = true := by decide +kernel
private theorem dual_wheel_4779_42 : block (wheelOk dualG dualD face inc) 4779 42 = true :=
  block_join (lo := 4779) (a := 21) (b := 21) dual_wheel_4779_21 dual_wheel_4800_21
private theorem dual_wheel_4738_83 : block (wheelOk dualG dualD face inc) 4738 83 = true :=
  block_join (lo := 4738) (a := 41) (b := 42) dual_wheel_4738_41 dual_wheel_4779_42
private theorem dual_wheel_4655_166 : block (wheelOk dualG dualD face inc) 4655 166 = true :=
  block_join (lo := 4655) (a := 83) (b := 83) dual_wheel_4655_83 dual_wheel_4738_83
private theorem dual_wheel_4821_20 : block (wheelOk dualG dualD face inc) 4821 20 = true := by decide +kernel
private theorem dual_wheel_4841_21 : block (wheelOk dualG dualD face inc) 4841 21 = true := by decide +kernel
private theorem dual_wheel_4821_41 : block (wheelOk dualG dualD face inc) 4821 41 = true :=
  block_join (lo := 4821) (a := 20) (b := 21) dual_wheel_4821_20 dual_wheel_4841_21
private theorem dual_wheel_4862_21 : block (wheelOk dualG dualD face inc) 4862 21 = true := by decide +kernel
private theorem dual_wheel_4883_21 : block (wheelOk dualG dualD face inc) 4883 21 = true := by decide +kernel
private theorem dual_wheel_4862_42 : block (wheelOk dualG dualD face inc) 4862 42 = true :=
  block_join (lo := 4862) (a := 21) (b := 21) dual_wheel_4862_21 dual_wheel_4883_21
private theorem dual_wheel_4821_83 : block (wheelOk dualG dualD face inc) 4821 83 = true :=
  block_join (lo := 4821) (a := 41) (b := 42) dual_wheel_4821_41 dual_wheel_4862_42
private theorem dual_wheel_4904_21 : block (wheelOk dualG dualD face inc) 4904 21 = true := by decide +kernel
private theorem dual_wheel_4925_21 : block (wheelOk dualG dualD face inc) 4925 21 = true := by decide +kernel
private theorem dual_wheel_4904_42 : block (wheelOk dualG dualD face inc) 4904 42 = true :=
  block_join (lo := 4904) (a := 21) (b := 21) dual_wheel_4904_21 dual_wheel_4925_21
private theorem dual_wheel_4946_21 : block (wheelOk dualG dualD face inc) 4946 21 = true := by decide +kernel
private theorem dual_wheel_4967_21 : block (wheelOk dualG dualD face inc) 4967 21 = true := by decide +kernel
private theorem dual_wheel_4946_42 : block (wheelOk dualG dualD face inc) 4946 42 = true :=
  block_join (lo := 4946) (a := 21) (b := 21) dual_wheel_4946_21 dual_wheel_4967_21
private theorem dual_wheel_4904_84 : block (wheelOk dualG dualD face inc) 4904 84 = true :=
  block_join (lo := 4904) (a := 42) (b := 42) dual_wheel_4904_42 dual_wheel_4946_42
private theorem dual_wheel_4821_167 : block (wheelOk dualG dualD face inc) 4821 167 = true :=
  block_join (lo := 4821) (a := 83) (b := 84) dual_wheel_4821_83 dual_wheel_4904_84
private theorem dual_wheel_4655_333 : block (wheelOk dualG dualD face inc) 4655 333 = true :=
  block_join (lo := 4655) (a := 166) (b := 167) dual_wheel_4655_166 dual_wheel_4821_167
private theorem dual_wheel_4988_20 : block (wheelOk dualG dualD face inc) 4988 20 = true := by decide +kernel
private theorem dual_wheel_5008_21 : block (wheelOk dualG dualD face inc) 5008 21 = true := by decide +kernel
private theorem dual_wheel_4988_41 : block (wheelOk dualG dualD face inc) 4988 41 = true :=
  block_join (lo := 4988) (a := 20) (b := 21) dual_wheel_4988_20 dual_wheel_5008_21
private theorem dual_wheel_5029_21 : block (wheelOk dualG dualD face inc) 5029 21 = true := by decide +kernel
private theorem dual_wheel_5050_21 : block (wheelOk dualG dualD face inc) 5050 21 = true := by decide +kernel
private theorem dual_wheel_5029_42 : block (wheelOk dualG dualD face inc) 5029 42 = true :=
  block_join (lo := 5029) (a := 21) (b := 21) dual_wheel_5029_21 dual_wheel_5050_21
private theorem dual_wheel_4988_83 : block (wheelOk dualG dualD face inc) 4988 83 = true :=
  block_join (lo := 4988) (a := 41) (b := 42) dual_wheel_4988_41 dual_wheel_5029_42
private theorem dual_wheel_5071_20 : block (wheelOk dualG dualD face inc) 5071 20 = true := by decide +kernel
private theorem dual_wheel_5091_21 : block (wheelOk dualG dualD face inc) 5091 21 = true := by decide +kernel
private theorem dual_wheel_5071_41 : block (wheelOk dualG dualD face inc) 5071 41 = true :=
  block_join (lo := 5071) (a := 20) (b := 21) dual_wheel_5071_20 dual_wheel_5091_21
private theorem dual_wheel_5112_21 : block (wheelOk dualG dualD face inc) 5112 21 = true := by decide +kernel
private theorem dual_wheel_5133_21 : block (wheelOk dualG dualD face inc) 5133 21 = true := by decide +kernel
private theorem dual_wheel_5112_42 : block (wheelOk dualG dualD face inc) 5112 42 = true :=
  block_join (lo := 5112) (a := 21) (b := 21) dual_wheel_5112_21 dual_wheel_5133_21
private theorem dual_wheel_5071_83 : block (wheelOk dualG dualD face inc) 5071 83 = true :=
  block_join (lo := 5071) (a := 41) (b := 42) dual_wheel_5071_41 dual_wheel_5112_42
private theorem dual_wheel_4988_166 : block (wheelOk dualG dualD face inc) 4988 166 = true :=
  block_join (lo := 4988) (a := 83) (b := 83) dual_wheel_4988_83 dual_wheel_5071_83
private theorem dual_wheel_5154_20 : block (wheelOk dualG dualD face inc) 5154 20 = true := by decide +kernel
private theorem dual_wheel_5174_21 : block (wheelOk dualG dualD face inc) 5174 21 = true := by decide +kernel
private theorem dual_wheel_5154_41 : block (wheelOk dualG dualD face inc) 5154 41 = true :=
  block_join (lo := 5154) (a := 20) (b := 21) dual_wheel_5154_20 dual_wheel_5174_21
private theorem dual_wheel_5195_21 : block (wheelOk dualG dualD face inc) 5195 21 = true := by decide +kernel
private theorem dual_wheel_5216_21 : block (wheelOk dualG dualD face inc) 5216 21 = true := by decide +kernel
private theorem dual_wheel_5195_42 : block (wheelOk dualG dualD face inc) 5195 42 = true :=
  block_join (lo := 5195) (a := 21) (b := 21) dual_wheel_5195_21 dual_wheel_5216_21
private theorem dual_wheel_5154_83 : block (wheelOk dualG dualD face inc) 5154 83 = true :=
  block_join (lo := 5154) (a := 41) (b := 42) dual_wheel_5154_41 dual_wheel_5195_42
private theorem dual_wheel_5237_21 : block (wheelOk dualG dualD face inc) 5237 21 = true := by decide +kernel
private theorem dual_wheel_5258_21 : block (wheelOk dualG dualD face inc) 5258 21 = true := by decide +kernel
private theorem dual_wheel_5237_42 : block (wheelOk dualG dualD face inc) 5237 42 = true :=
  block_join (lo := 5237) (a := 21) (b := 21) dual_wheel_5237_21 dual_wheel_5258_21
private theorem dual_wheel_5279_21 : block (wheelOk dualG dualD face inc) 5279 21 = true := by decide +kernel
private theorem dual_wheel_5300_21 : block (wheelOk dualG dualD face inc) 5300 21 = true := by decide +kernel
private theorem dual_wheel_5279_42 : block (wheelOk dualG dualD face inc) 5279 42 = true :=
  block_join (lo := 5279) (a := 21) (b := 21) dual_wheel_5279_21 dual_wheel_5300_21
private theorem dual_wheel_5237_84 : block (wheelOk dualG dualD face inc) 5237 84 = true :=
  block_join (lo := 5237) (a := 42) (b := 42) dual_wheel_5237_42 dual_wheel_5279_42
private theorem dual_wheel_5154_167 : block (wheelOk dualG dualD face inc) 5154 167 = true :=
  block_join (lo := 5154) (a := 83) (b := 84) dual_wheel_5154_83 dual_wheel_5237_84
private theorem dual_wheel_4988_333 : block (wheelOk dualG dualD face inc) 4988 333 = true :=
  block_join (lo := 4988) (a := 166) (b := 167) dual_wheel_4988_166 dual_wheel_5154_167
private theorem dual_wheel_4655_666 : block (wheelOk dualG dualD face inc) 4655 666 = true :=
  block_join (lo := 4655) (a := 333) (b := 333) dual_wheel_4655_333 dual_wheel_4988_333
private theorem dual_wheel_3990_1331 : block (wheelOk dualG dualD face inc) 3990 1331 = true :=
  block_join (lo := 3990) (a := 665) (b := 666) dual_wheel_3990_665 dual_wheel_4655_666
private theorem dual_wheel_2660_2661 : block (wheelOk dualG dualD face inc) 2660 2661 = true :=
  block_join (lo := 2660) (a := 1330) (b := 1331) dual_wheel_2660_1330 dual_wheel_3990_1331
private theorem dual_wheel_0_5321 : block (wheelOk dualG dualD face inc) 0 5321 = true :=
  block_join (lo := 0) (a := 2660) (b := 2661) dual_wheel_0_2660 dual_wheel_2660_2661
private theorem dual_wheel_5321_20 : block (wheelOk dualG dualD face inc) 5321 20 = true := by decide +kernel
private theorem dual_wheel_5341_21 : block (wheelOk dualG dualD face inc) 5341 21 = true := by decide +kernel
private theorem dual_wheel_5321_41 : block (wheelOk dualG dualD face inc) 5321 41 = true :=
  block_join (lo := 5321) (a := 20) (b := 21) dual_wheel_5321_20 dual_wheel_5341_21
private theorem dual_wheel_5362_21 : block (wheelOk dualG dualD face inc) 5362 21 = true := by decide +kernel
private theorem dual_wheel_5383_21 : block (wheelOk dualG dualD face inc) 5383 21 = true := by decide +kernel
private theorem dual_wheel_5362_42 : block (wheelOk dualG dualD face inc) 5362 42 = true :=
  block_join (lo := 5362) (a := 21) (b := 21) dual_wheel_5362_21 dual_wheel_5383_21
private theorem dual_wheel_5321_83 : block (wheelOk dualG dualD face inc) 5321 83 = true :=
  block_join (lo := 5321) (a := 41) (b := 42) dual_wheel_5321_41 dual_wheel_5362_42
private theorem dual_wheel_5404_20 : block (wheelOk dualG dualD face inc) 5404 20 = true := by decide +kernel
private theorem dual_wheel_5424_21 : block (wheelOk dualG dualD face inc) 5424 21 = true := by decide +kernel
private theorem dual_wheel_5404_41 : block (wheelOk dualG dualD face inc) 5404 41 = true :=
  block_join (lo := 5404) (a := 20) (b := 21) dual_wheel_5404_20 dual_wheel_5424_21
private theorem dual_wheel_5445_21 : block (wheelOk dualG dualD face inc) 5445 21 = true := by decide +kernel
private theorem dual_wheel_5466_21 : block (wheelOk dualG dualD face inc) 5466 21 = true := by decide +kernel
private theorem dual_wheel_5445_42 : block (wheelOk dualG dualD face inc) 5445 42 = true :=
  block_join (lo := 5445) (a := 21) (b := 21) dual_wheel_5445_21 dual_wheel_5466_21
private theorem dual_wheel_5404_83 : block (wheelOk dualG dualD face inc) 5404 83 = true :=
  block_join (lo := 5404) (a := 41) (b := 42) dual_wheel_5404_41 dual_wheel_5445_42
private theorem dual_wheel_5321_166 : block (wheelOk dualG dualD face inc) 5321 166 = true :=
  block_join (lo := 5321) (a := 83) (b := 83) dual_wheel_5321_83 dual_wheel_5404_83
private theorem dual_wheel_5487_20 : block (wheelOk dualG dualD face inc) 5487 20 = true := by decide +kernel
private theorem dual_wheel_5507_21 : block (wheelOk dualG dualD face inc) 5507 21 = true := by decide +kernel
private theorem dual_wheel_5487_41 : block (wheelOk dualG dualD face inc) 5487 41 = true :=
  block_join (lo := 5487) (a := 20) (b := 21) dual_wheel_5487_20 dual_wheel_5507_21
private theorem dual_wheel_5528_21 : block (wheelOk dualG dualD face inc) 5528 21 = true := by decide +kernel
private theorem dual_wheel_5549_21 : block (wheelOk dualG dualD face inc) 5549 21 = true := by decide +kernel
private theorem dual_wheel_5528_42 : block (wheelOk dualG dualD face inc) 5528 42 = true :=
  block_join (lo := 5528) (a := 21) (b := 21) dual_wheel_5528_21 dual_wheel_5549_21
private theorem dual_wheel_5487_83 : block (wheelOk dualG dualD face inc) 5487 83 = true :=
  block_join (lo := 5487) (a := 41) (b := 42) dual_wheel_5487_41 dual_wheel_5528_42
private theorem dual_wheel_5570_20 : block (wheelOk dualG dualD face inc) 5570 20 = true := by decide +kernel
private theorem dual_wheel_5590_21 : block (wheelOk dualG dualD face inc) 5590 21 = true := by decide +kernel
private theorem dual_wheel_5570_41 : block (wheelOk dualG dualD face inc) 5570 41 = true :=
  block_join (lo := 5570) (a := 20) (b := 21) dual_wheel_5570_20 dual_wheel_5590_21
private theorem dual_wheel_5611_21 : block (wheelOk dualG dualD face inc) 5611 21 = true := by decide +kernel
private theorem dual_wheel_5632_21 : block (wheelOk dualG dualD face inc) 5632 21 = true := by decide +kernel
private theorem dual_wheel_5611_42 : block (wheelOk dualG dualD face inc) 5611 42 = true :=
  block_join (lo := 5611) (a := 21) (b := 21) dual_wheel_5611_21 dual_wheel_5632_21
private theorem dual_wheel_5570_83 : block (wheelOk dualG dualD face inc) 5570 83 = true :=
  block_join (lo := 5570) (a := 41) (b := 42) dual_wheel_5570_41 dual_wheel_5611_42
private theorem dual_wheel_5487_166 : block (wheelOk dualG dualD face inc) 5487 166 = true :=
  block_join (lo := 5487) (a := 83) (b := 83) dual_wheel_5487_83 dual_wheel_5570_83
private theorem dual_wheel_5321_332 : block (wheelOk dualG dualD face inc) 5321 332 = true :=
  block_join (lo := 5321) (a := 166) (b := 166) dual_wheel_5321_166 dual_wheel_5487_166
private theorem dual_wheel_5653_20 : block (wheelOk dualG dualD face inc) 5653 20 = true := by decide +kernel
private theorem dual_wheel_5673_21 : block (wheelOk dualG dualD face inc) 5673 21 = true := by decide +kernel
private theorem dual_wheel_5653_41 : block (wheelOk dualG dualD face inc) 5653 41 = true :=
  block_join (lo := 5653) (a := 20) (b := 21) dual_wheel_5653_20 dual_wheel_5673_21
private theorem dual_wheel_5694_21 : block (wheelOk dualG dualD face inc) 5694 21 = true := by decide +kernel
private theorem dual_wheel_5715_21 : block (wheelOk dualG dualD face inc) 5715 21 = true := by decide +kernel
private theorem dual_wheel_5694_42 : block (wheelOk dualG dualD face inc) 5694 42 = true :=
  block_join (lo := 5694) (a := 21) (b := 21) dual_wheel_5694_21 dual_wheel_5715_21
private theorem dual_wheel_5653_83 : block (wheelOk dualG dualD face inc) 5653 83 = true :=
  block_join (lo := 5653) (a := 41) (b := 42) dual_wheel_5653_41 dual_wheel_5694_42
private theorem dual_wheel_5736_20 : block (wheelOk dualG dualD face inc) 5736 20 = true := by decide +kernel
private theorem dual_wheel_5756_21 : block (wheelOk dualG dualD face inc) 5756 21 = true := by decide +kernel
private theorem dual_wheel_5736_41 : block (wheelOk dualG dualD face inc) 5736 41 = true :=
  block_join (lo := 5736) (a := 20) (b := 21) dual_wheel_5736_20 dual_wheel_5756_21
private theorem dual_wheel_5777_21 : block (wheelOk dualG dualD face inc) 5777 21 = true := by decide +kernel
private theorem dual_wheel_5798_21 : block (wheelOk dualG dualD face inc) 5798 21 = true := by decide +kernel
private theorem dual_wheel_5777_42 : block (wheelOk dualG dualD face inc) 5777 42 = true :=
  block_join (lo := 5777) (a := 21) (b := 21) dual_wheel_5777_21 dual_wheel_5798_21
private theorem dual_wheel_5736_83 : block (wheelOk dualG dualD face inc) 5736 83 = true :=
  block_join (lo := 5736) (a := 41) (b := 42) dual_wheel_5736_41 dual_wheel_5777_42
private theorem dual_wheel_5653_166 : block (wheelOk dualG dualD face inc) 5653 166 = true :=
  block_join (lo := 5653) (a := 83) (b := 83) dual_wheel_5653_83 dual_wheel_5736_83
private theorem dual_wheel_5819_20 : block (wheelOk dualG dualD face inc) 5819 20 = true := by decide +kernel
private theorem dual_wheel_5839_21 : block (wheelOk dualG dualD face inc) 5839 21 = true := by decide +kernel
private theorem dual_wheel_5819_41 : block (wheelOk dualG dualD face inc) 5819 41 = true :=
  block_join (lo := 5819) (a := 20) (b := 21) dual_wheel_5819_20 dual_wheel_5839_21
private theorem dual_wheel_5860_21 : block (wheelOk dualG dualD face inc) 5860 21 = true := by decide +kernel
private theorem dual_wheel_5881_21 : block (wheelOk dualG dualD face inc) 5881 21 = true := by decide +kernel
private theorem dual_wheel_5860_42 : block (wheelOk dualG dualD face inc) 5860 42 = true :=
  block_join (lo := 5860) (a := 21) (b := 21) dual_wheel_5860_21 dual_wheel_5881_21
private theorem dual_wheel_5819_83 : block (wheelOk dualG dualD face inc) 5819 83 = true :=
  block_join (lo := 5819) (a := 41) (b := 42) dual_wheel_5819_41 dual_wheel_5860_42
private theorem dual_wheel_5902_21 : block (wheelOk dualG dualD face inc) 5902 21 = true := by decide +kernel
private theorem dual_wheel_5923_21 : block (wheelOk dualG dualD face inc) 5923 21 = true := by decide +kernel
private theorem dual_wheel_5902_42 : block (wheelOk dualG dualD face inc) 5902 42 = true :=
  block_join (lo := 5902) (a := 21) (b := 21) dual_wheel_5902_21 dual_wheel_5923_21
private theorem dual_wheel_5944_21 : block (wheelOk dualG dualD face inc) 5944 21 = true := by decide +kernel
private theorem dual_wheel_5965_21 : block (wheelOk dualG dualD face inc) 5965 21 = true := by decide +kernel
private theorem dual_wheel_5944_42 : block (wheelOk dualG dualD face inc) 5944 42 = true :=
  block_join (lo := 5944) (a := 21) (b := 21) dual_wheel_5944_21 dual_wheel_5965_21
private theorem dual_wheel_5902_84 : block (wheelOk dualG dualD face inc) 5902 84 = true :=
  block_join (lo := 5902) (a := 42) (b := 42) dual_wheel_5902_42 dual_wheel_5944_42
private theorem dual_wheel_5819_167 : block (wheelOk dualG dualD face inc) 5819 167 = true :=
  block_join (lo := 5819) (a := 83) (b := 84) dual_wheel_5819_83 dual_wheel_5902_84
private theorem dual_wheel_5653_333 : block (wheelOk dualG dualD face inc) 5653 333 = true :=
  block_join (lo := 5653) (a := 166) (b := 167) dual_wheel_5653_166 dual_wheel_5819_167
private theorem dual_wheel_5321_665 : block (wheelOk dualG dualD face inc) 5321 665 = true :=
  block_join (lo := 5321) (a := 332) (b := 333) dual_wheel_5321_332 dual_wheel_5653_333
private theorem dual_wheel_5986_20 : block (wheelOk dualG dualD face inc) 5986 20 = true := by decide +kernel
private theorem dual_wheel_6006_21 : block (wheelOk dualG dualD face inc) 6006 21 = true := by decide +kernel
private theorem dual_wheel_5986_41 : block (wheelOk dualG dualD face inc) 5986 41 = true :=
  block_join (lo := 5986) (a := 20) (b := 21) dual_wheel_5986_20 dual_wheel_6006_21
private theorem dual_wheel_6027_21 : block (wheelOk dualG dualD face inc) 6027 21 = true := by decide +kernel
private theorem dual_wheel_6048_21 : block (wheelOk dualG dualD face inc) 6048 21 = true := by decide +kernel
private theorem dual_wheel_6027_42 : block (wheelOk dualG dualD face inc) 6027 42 = true :=
  block_join (lo := 6027) (a := 21) (b := 21) dual_wheel_6027_21 dual_wheel_6048_21
private theorem dual_wheel_5986_83 : block (wheelOk dualG dualD face inc) 5986 83 = true :=
  block_join (lo := 5986) (a := 41) (b := 42) dual_wheel_5986_41 dual_wheel_6027_42
private theorem dual_wheel_6069_20 : block (wheelOk dualG dualD face inc) 6069 20 = true := by decide +kernel
private theorem dual_wheel_6089_21 : block (wheelOk dualG dualD face inc) 6089 21 = true := by decide +kernel
private theorem dual_wheel_6069_41 : block (wheelOk dualG dualD face inc) 6069 41 = true :=
  block_join (lo := 6069) (a := 20) (b := 21) dual_wheel_6069_20 dual_wheel_6089_21
private theorem dual_wheel_6110_21 : block (wheelOk dualG dualD face inc) 6110 21 = true := by decide +kernel
private theorem dual_wheel_6131_21 : block (wheelOk dualG dualD face inc) 6131 21 = true := by decide +kernel
private theorem dual_wheel_6110_42 : block (wheelOk dualG dualD face inc) 6110 42 = true :=
  block_join (lo := 6110) (a := 21) (b := 21) dual_wheel_6110_21 dual_wheel_6131_21
private theorem dual_wheel_6069_83 : block (wheelOk dualG dualD face inc) 6069 83 = true :=
  block_join (lo := 6069) (a := 41) (b := 42) dual_wheel_6069_41 dual_wheel_6110_42
private theorem dual_wheel_5986_166 : block (wheelOk dualG dualD face inc) 5986 166 = true :=
  block_join (lo := 5986) (a := 83) (b := 83) dual_wheel_5986_83 dual_wheel_6069_83
private theorem dual_wheel_6152_20 : block (wheelOk dualG dualD face inc) 6152 20 = true := by decide +kernel
private theorem dual_wheel_6172_21 : block (wheelOk dualG dualD face inc) 6172 21 = true := by decide +kernel
private theorem dual_wheel_6152_41 : block (wheelOk dualG dualD face inc) 6152 41 = true :=
  block_join (lo := 6152) (a := 20) (b := 21) dual_wheel_6152_20 dual_wheel_6172_21
private theorem dual_wheel_6193_21 : block (wheelOk dualG dualD face inc) 6193 21 = true := by decide +kernel
private theorem dual_wheel_6214_21 : block (wheelOk dualG dualD face inc) 6214 21 = true := by decide +kernel
private theorem dual_wheel_6193_42 : block (wheelOk dualG dualD face inc) 6193 42 = true :=
  block_join (lo := 6193) (a := 21) (b := 21) dual_wheel_6193_21 dual_wheel_6214_21
private theorem dual_wheel_6152_83 : block (wheelOk dualG dualD face inc) 6152 83 = true :=
  block_join (lo := 6152) (a := 41) (b := 42) dual_wheel_6152_41 dual_wheel_6193_42
private theorem dual_wheel_6235_20 : block (wheelOk dualG dualD face inc) 6235 20 = true := by decide +kernel
private theorem dual_wheel_6255_21 : block (wheelOk dualG dualD face inc) 6255 21 = true := by decide +kernel
private theorem dual_wheel_6235_41 : block (wheelOk dualG dualD face inc) 6235 41 = true :=
  block_join (lo := 6235) (a := 20) (b := 21) dual_wheel_6235_20 dual_wheel_6255_21
private theorem dual_wheel_6276_21 : block (wheelOk dualG dualD face inc) 6276 21 = true := by decide +kernel
private theorem dual_wheel_6297_21 : block (wheelOk dualG dualD face inc) 6297 21 = true := by decide +kernel
private theorem dual_wheel_6276_42 : block (wheelOk dualG dualD face inc) 6276 42 = true :=
  block_join (lo := 6276) (a := 21) (b := 21) dual_wheel_6276_21 dual_wheel_6297_21
private theorem dual_wheel_6235_83 : block (wheelOk dualG dualD face inc) 6235 83 = true :=
  block_join (lo := 6235) (a := 41) (b := 42) dual_wheel_6235_41 dual_wheel_6276_42
private theorem dual_wheel_6152_166 : block (wheelOk dualG dualD face inc) 6152 166 = true :=
  block_join (lo := 6152) (a := 83) (b := 83) dual_wheel_6152_83 dual_wheel_6235_83
private theorem dual_wheel_5986_332 : block (wheelOk dualG dualD face inc) 5986 332 = true :=
  block_join (lo := 5986) (a := 166) (b := 166) dual_wheel_5986_166 dual_wheel_6152_166
private theorem dual_wheel_6318_20 : block (wheelOk dualG dualD face inc) 6318 20 = true := by decide +kernel
private theorem dual_wheel_6338_21 : block (wheelOk dualG dualD face inc) 6338 21 = true := by decide +kernel
private theorem dual_wheel_6318_41 : block (wheelOk dualG dualD face inc) 6318 41 = true :=
  block_join (lo := 6318) (a := 20) (b := 21) dual_wheel_6318_20 dual_wheel_6338_21
private theorem dual_wheel_6359_21 : block (wheelOk dualG dualD face inc) 6359 21 = true := by decide +kernel
private theorem dual_wheel_6380_21 : block (wheelOk dualG dualD face inc) 6380 21 = true := by decide +kernel
private theorem dual_wheel_6359_42 : block (wheelOk dualG dualD face inc) 6359 42 = true :=
  block_join (lo := 6359) (a := 21) (b := 21) dual_wheel_6359_21 dual_wheel_6380_21
private theorem dual_wheel_6318_83 : block (wheelOk dualG dualD face inc) 6318 83 = true :=
  block_join (lo := 6318) (a := 41) (b := 42) dual_wheel_6318_41 dual_wheel_6359_42
private theorem dual_wheel_6401_20 : block (wheelOk dualG dualD face inc) 6401 20 = true := by decide +kernel
private theorem dual_wheel_6421_21 : block (wheelOk dualG dualD face inc) 6421 21 = true := by decide +kernel
private theorem dual_wheel_6401_41 : block (wheelOk dualG dualD face inc) 6401 41 = true :=
  block_join (lo := 6401) (a := 20) (b := 21) dual_wheel_6401_20 dual_wheel_6421_21
private theorem dual_wheel_6442_21 : block (wheelOk dualG dualD face inc) 6442 21 = true := by decide +kernel
private theorem dual_wheel_6463_21 : block (wheelOk dualG dualD face inc) 6463 21 = true := by decide +kernel
private theorem dual_wheel_6442_42 : block (wheelOk dualG dualD face inc) 6442 42 = true :=
  block_join (lo := 6442) (a := 21) (b := 21) dual_wheel_6442_21 dual_wheel_6463_21
private theorem dual_wheel_6401_83 : block (wheelOk dualG dualD face inc) 6401 83 = true :=
  block_join (lo := 6401) (a := 41) (b := 42) dual_wheel_6401_41 dual_wheel_6442_42
private theorem dual_wheel_6318_166 : block (wheelOk dualG dualD face inc) 6318 166 = true :=
  block_join (lo := 6318) (a := 83) (b := 83) dual_wheel_6318_83 dual_wheel_6401_83
private theorem dual_wheel_6484_20 : block (wheelOk dualG dualD face inc) 6484 20 = true := by decide +kernel
private theorem dual_wheel_6504_21 : block (wheelOk dualG dualD face inc) 6504 21 = true := by decide +kernel
private theorem dual_wheel_6484_41 : block (wheelOk dualG dualD face inc) 6484 41 = true :=
  block_join (lo := 6484) (a := 20) (b := 21) dual_wheel_6484_20 dual_wheel_6504_21
private theorem dual_wheel_6525_21 : block (wheelOk dualG dualD face inc) 6525 21 = true := by decide +kernel
private theorem dual_wheel_6546_21 : block (wheelOk dualG dualD face inc) 6546 21 = true := by decide +kernel
private theorem dual_wheel_6525_42 : block (wheelOk dualG dualD face inc) 6525 42 = true :=
  block_join (lo := 6525) (a := 21) (b := 21) dual_wheel_6525_21 dual_wheel_6546_21
private theorem dual_wheel_6484_83 : block (wheelOk dualG dualD face inc) 6484 83 = true :=
  block_join (lo := 6484) (a := 41) (b := 42) dual_wheel_6484_41 dual_wheel_6525_42
private theorem dual_wheel_6567_21 : block (wheelOk dualG dualD face inc) 6567 21 = true := by decide +kernel
private theorem dual_wheel_6588_21 : block (wheelOk dualG dualD face inc) 6588 21 = true := by decide +kernel
private theorem dual_wheel_6567_42 : block (wheelOk dualG dualD face inc) 6567 42 = true :=
  block_join (lo := 6567) (a := 21) (b := 21) dual_wheel_6567_21 dual_wheel_6588_21
private theorem dual_wheel_6609_21 : block (wheelOk dualG dualD face inc) 6609 21 = true := by decide +kernel
private theorem dual_wheel_6630_21 : block (wheelOk dualG dualD face inc) 6630 21 = true := by decide +kernel
private theorem dual_wheel_6609_42 : block (wheelOk dualG dualD face inc) 6609 42 = true :=
  block_join (lo := 6609) (a := 21) (b := 21) dual_wheel_6609_21 dual_wheel_6630_21
private theorem dual_wheel_6567_84 : block (wheelOk dualG dualD face inc) 6567 84 = true :=
  block_join (lo := 6567) (a := 42) (b := 42) dual_wheel_6567_42 dual_wheel_6609_42
private theorem dual_wheel_6484_167 : block (wheelOk dualG dualD face inc) 6484 167 = true :=
  block_join (lo := 6484) (a := 83) (b := 84) dual_wheel_6484_83 dual_wheel_6567_84
private theorem dual_wheel_6318_333 : block (wheelOk dualG dualD face inc) 6318 333 = true :=
  block_join (lo := 6318) (a := 166) (b := 167) dual_wheel_6318_166 dual_wheel_6484_167
private theorem dual_wheel_5986_665 : block (wheelOk dualG dualD face inc) 5986 665 = true :=
  block_join (lo := 5986) (a := 332) (b := 333) dual_wheel_5986_332 dual_wheel_6318_333
private theorem dual_wheel_5321_1330 : block (wheelOk dualG dualD face inc) 5321 1330 = true :=
  block_join (lo := 5321) (a := 665) (b := 665) dual_wheel_5321_665 dual_wheel_5986_665
private theorem dual_wheel_6651_20 : block (wheelOk dualG dualD face inc) 6651 20 = true := by decide +kernel
private theorem dual_wheel_6671_21 : block (wheelOk dualG dualD face inc) 6671 21 = true := by decide +kernel
private theorem dual_wheel_6651_41 : block (wheelOk dualG dualD face inc) 6651 41 = true :=
  block_join (lo := 6651) (a := 20) (b := 21) dual_wheel_6651_20 dual_wheel_6671_21
private theorem dual_wheel_6692_21 : block (wheelOk dualG dualD face inc) 6692 21 = true := by decide +kernel
private theorem dual_wheel_6713_21 : block (wheelOk dualG dualD face inc) 6713 21 = true := by decide +kernel
private theorem dual_wheel_6692_42 : block (wheelOk dualG dualD face inc) 6692 42 = true :=
  block_join (lo := 6692) (a := 21) (b := 21) dual_wheel_6692_21 dual_wheel_6713_21
private theorem dual_wheel_6651_83 : block (wheelOk dualG dualD face inc) 6651 83 = true :=
  block_join (lo := 6651) (a := 41) (b := 42) dual_wheel_6651_41 dual_wheel_6692_42
private theorem dual_wheel_6734_20 : block (wheelOk dualG dualD face inc) 6734 20 = true := by decide +kernel
private theorem dual_wheel_6754_21 : block (wheelOk dualG dualD face inc) 6754 21 = true := by decide +kernel
private theorem dual_wheel_6734_41 : block (wheelOk dualG dualD face inc) 6734 41 = true :=
  block_join (lo := 6734) (a := 20) (b := 21) dual_wheel_6734_20 dual_wheel_6754_21
private theorem dual_wheel_6775_21 : block (wheelOk dualG dualD face inc) 6775 21 = true := by decide +kernel
private theorem dual_wheel_6796_21 : block (wheelOk dualG dualD face inc) 6796 21 = true := by decide +kernel
private theorem dual_wheel_6775_42 : block (wheelOk dualG dualD face inc) 6775 42 = true :=
  block_join (lo := 6775) (a := 21) (b := 21) dual_wheel_6775_21 dual_wheel_6796_21
private theorem dual_wheel_6734_83 : block (wheelOk dualG dualD face inc) 6734 83 = true :=
  block_join (lo := 6734) (a := 41) (b := 42) dual_wheel_6734_41 dual_wheel_6775_42
private theorem dual_wheel_6651_166 : block (wheelOk dualG dualD face inc) 6651 166 = true :=
  block_join (lo := 6651) (a := 83) (b := 83) dual_wheel_6651_83 dual_wheel_6734_83
private theorem dual_wheel_6817_20 : block (wheelOk dualG dualD face inc) 6817 20 = true := by decide +kernel
private theorem dual_wheel_6837_21 : block (wheelOk dualG dualD face inc) 6837 21 = true := by decide +kernel
private theorem dual_wheel_6817_41 : block (wheelOk dualG dualD face inc) 6817 41 = true :=
  block_join (lo := 6817) (a := 20) (b := 21) dual_wheel_6817_20 dual_wheel_6837_21
private theorem dual_wheel_6858_21 : block (wheelOk dualG dualD face inc) 6858 21 = true := by decide +kernel
private theorem dual_wheel_6879_21 : block (wheelOk dualG dualD face inc) 6879 21 = true := by decide +kernel
private theorem dual_wheel_6858_42 : block (wheelOk dualG dualD face inc) 6858 42 = true :=
  block_join (lo := 6858) (a := 21) (b := 21) dual_wheel_6858_21 dual_wheel_6879_21
private theorem dual_wheel_6817_83 : block (wheelOk dualG dualD face inc) 6817 83 = true :=
  block_join (lo := 6817) (a := 41) (b := 42) dual_wheel_6817_41 dual_wheel_6858_42
private theorem dual_wheel_6900_20 : block (wheelOk dualG dualD face inc) 6900 20 = true := by decide +kernel
private theorem dual_wheel_6920_21 : block (wheelOk dualG dualD face inc) 6920 21 = true := by decide +kernel
private theorem dual_wheel_6900_41 : block (wheelOk dualG dualD face inc) 6900 41 = true :=
  block_join (lo := 6900) (a := 20) (b := 21) dual_wheel_6900_20 dual_wheel_6920_21
private theorem dual_wheel_6941_21 : block (wheelOk dualG dualD face inc) 6941 21 = true := by decide +kernel
private theorem dual_wheel_6962_21 : block (wheelOk dualG dualD face inc) 6962 21 = true := by decide +kernel
private theorem dual_wheel_6941_42 : block (wheelOk dualG dualD face inc) 6941 42 = true :=
  block_join (lo := 6941) (a := 21) (b := 21) dual_wheel_6941_21 dual_wheel_6962_21
private theorem dual_wheel_6900_83 : block (wheelOk dualG dualD face inc) 6900 83 = true :=
  block_join (lo := 6900) (a := 41) (b := 42) dual_wheel_6900_41 dual_wheel_6941_42
private theorem dual_wheel_6817_166 : block (wheelOk dualG dualD face inc) 6817 166 = true :=
  block_join (lo := 6817) (a := 83) (b := 83) dual_wheel_6817_83 dual_wheel_6900_83
private theorem dual_wheel_6651_332 : block (wheelOk dualG dualD face inc) 6651 332 = true :=
  block_join (lo := 6651) (a := 166) (b := 166) dual_wheel_6651_166 dual_wheel_6817_166
private theorem dual_wheel_6983_20 : block (wheelOk dualG dualD face inc) 6983 20 = true := by decide +kernel
private theorem dual_wheel_7003_21 : block (wheelOk dualG dualD face inc) 7003 21 = true := by decide +kernel
private theorem dual_wheel_6983_41 : block (wheelOk dualG dualD face inc) 6983 41 = true :=
  block_join (lo := 6983) (a := 20) (b := 21) dual_wheel_6983_20 dual_wheel_7003_21
private theorem dual_wheel_7024_21 : block (wheelOk dualG dualD face inc) 7024 21 = true := by decide +kernel
private theorem dual_wheel_7045_21 : block (wheelOk dualG dualD face inc) 7045 21 = true := by decide +kernel
private theorem dual_wheel_7024_42 : block (wheelOk dualG dualD face inc) 7024 42 = true :=
  block_join (lo := 7024) (a := 21) (b := 21) dual_wheel_7024_21 dual_wheel_7045_21
private theorem dual_wheel_6983_83 : block (wheelOk dualG dualD face inc) 6983 83 = true :=
  block_join (lo := 6983) (a := 41) (b := 42) dual_wheel_6983_41 dual_wheel_7024_42
private theorem dual_wheel_7066_20 : block (wheelOk dualG dualD face inc) 7066 20 = true := by decide +kernel
private theorem dual_wheel_7086_21 : block (wheelOk dualG dualD face inc) 7086 21 = true := by decide +kernel
private theorem dual_wheel_7066_41 : block (wheelOk dualG dualD face inc) 7066 41 = true :=
  block_join (lo := 7066) (a := 20) (b := 21) dual_wheel_7066_20 dual_wheel_7086_21
private theorem dual_wheel_7107_21 : block (wheelOk dualG dualD face inc) 7107 21 = true := by decide +kernel
private theorem dual_wheel_7128_21 : block (wheelOk dualG dualD face inc) 7128 21 = true := by decide +kernel
private theorem dual_wheel_7107_42 : block (wheelOk dualG dualD face inc) 7107 42 = true :=
  block_join (lo := 7107) (a := 21) (b := 21) dual_wheel_7107_21 dual_wheel_7128_21
private theorem dual_wheel_7066_83 : block (wheelOk dualG dualD face inc) 7066 83 = true :=
  block_join (lo := 7066) (a := 41) (b := 42) dual_wheel_7066_41 dual_wheel_7107_42
private theorem dual_wheel_6983_166 : block (wheelOk dualG dualD face inc) 6983 166 = true :=
  block_join (lo := 6983) (a := 83) (b := 83) dual_wheel_6983_83 dual_wheel_7066_83
private theorem dual_wheel_7149_20 : block (wheelOk dualG dualD face inc) 7149 20 = true := by decide +kernel
private theorem dual_wheel_7169_21 : block (wheelOk dualG dualD face inc) 7169 21 = true := by decide +kernel
private theorem dual_wheel_7149_41 : block (wheelOk dualG dualD face inc) 7149 41 = true :=
  block_join (lo := 7149) (a := 20) (b := 21) dual_wheel_7149_20 dual_wheel_7169_21
private theorem dual_wheel_7190_21 : block (wheelOk dualG dualD face inc) 7190 21 = true := by decide +kernel
private theorem dual_wheel_7211_21 : block (wheelOk dualG dualD face inc) 7211 21 = true := by decide +kernel
private theorem dual_wheel_7190_42 : block (wheelOk dualG dualD face inc) 7190 42 = true :=
  block_join (lo := 7190) (a := 21) (b := 21) dual_wheel_7190_21 dual_wheel_7211_21
private theorem dual_wheel_7149_83 : block (wheelOk dualG dualD face inc) 7149 83 = true :=
  block_join (lo := 7149) (a := 41) (b := 42) dual_wheel_7149_41 dual_wheel_7190_42
private theorem dual_wheel_7232_21 : block (wheelOk dualG dualD face inc) 7232 21 = true := by decide +kernel
private theorem dual_wheel_7253_21 : block (wheelOk dualG dualD face inc) 7253 21 = true := by decide +kernel
private theorem dual_wheel_7232_42 : block (wheelOk dualG dualD face inc) 7232 42 = true :=
  block_join (lo := 7232) (a := 21) (b := 21) dual_wheel_7232_21 dual_wheel_7253_21
private theorem dual_wheel_7274_21 : block (wheelOk dualG dualD face inc) 7274 21 = true := by decide +kernel
private theorem dual_wheel_7295_21 : block (wheelOk dualG dualD face inc) 7295 21 = true := by decide +kernel
private theorem dual_wheel_7274_42 : block (wheelOk dualG dualD face inc) 7274 42 = true :=
  block_join (lo := 7274) (a := 21) (b := 21) dual_wheel_7274_21 dual_wheel_7295_21
private theorem dual_wheel_7232_84 : block (wheelOk dualG dualD face inc) 7232 84 = true :=
  block_join (lo := 7232) (a := 42) (b := 42) dual_wheel_7232_42 dual_wheel_7274_42
private theorem dual_wheel_7149_167 : block (wheelOk dualG dualD face inc) 7149 167 = true :=
  block_join (lo := 7149) (a := 83) (b := 84) dual_wheel_7149_83 dual_wheel_7232_84
private theorem dual_wheel_6983_333 : block (wheelOk dualG dualD face inc) 6983 333 = true :=
  block_join (lo := 6983) (a := 166) (b := 167) dual_wheel_6983_166 dual_wheel_7149_167
private theorem dual_wheel_6651_665 : block (wheelOk dualG dualD face inc) 6651 665 = true :=
  block_join (lo := 6651) (a := 332) (b := 333) dual_wheel_6651_332 dual_wheel_6983_333
private theorem dual_wheel_7316_20 : block (wheelOk dualG dualD face inc) 7316 20 = true := by decide +kernel
private theorem dual_wheel_7336_21 : block (wheelOk dualG dualD face inc) 7336 21 = true := by decide +kernel
private theorem dual_wheel_7316_41 : block (wheelOk dualG dualD face inc) 7316 41 = true :=
  block_join (lo := 7316) (a := 20) (b := 21) dual_wheel_7316_20 dual_wheel_7336_21
private theorem dual_wheel_7357_21 : block (wheelOk dualG dualD face inc) 7357 21 = true := by decide +kernel
private theorem dual_wheel_7378_21 : block (wheelOk dualG dualD face inc) 7378 21 = true := by decide +kernel
private theorem dual_wheel_7357_42 : block (wheelOk dualG dualD face inc) 7357 42 = true :=
  block_join (lo := 7357) (a := 21) (b := 21) dual_wheel_7357_21 dual_wheel_7378_21
private theorem dual_wheel_7316_83 : block (wheelOk dualG dualD face inc) 7316 83 = true :=
  block_join (lo := 7316) (a := 41) (b := 42) dual_wheel_7316_41 dual_wheel_7357_42
private theorem dual_wheel_7399_20 : block (wheelOk dualG dualD face inc) 7399 20 = true := by decide +kernel
private theorem dual_wheel_7419_21 : block (wheelOk dualG dualD face inc) 7419 21 = true := by decide +kernel
private theorem dual_wheel_7399_41 : block (wheelOk dualG dualD face inc) 7399 41 = true :=
  block_join (lo := 7399) (a := 20) (b := 21) dual_wheel_7399_20 dual_wheel_7419_21
private theorem dual_wheel_7440_21 : block (wheelOk dualG dualD face inc) 7440 21 = true := by decide +kernel
private theorem dual_wheel_7461_21 : block (wheelOk dualG dualD face inc) 7461 21 = true := by decide +kernel
private theorem dual_wheel_7440_42 : block (wheelOk dualG dualD face inc) 7440 42 = true :=
  block_join (lo := 7440) (a := 21) (b := 21) dual_wheel_7440_21 dual_wheel_7461_21
private theorem dual_wheel_7399_83 : block (wheelOk dualG dualD face inc) 7399 83 = true :=
  block_join (lo := 7399) (a := 41) (b := 42) dual_wheel_7399_41 dual_wheel_7440_42
private theorem dual_wheel_7316_166 : block (wheelOk dualG dualD face inc) 7316 166 = true :=
  block_join (lo := 7316) (a := 83) (b := 83) dual_wheel_7316_83 dual_wheel_7399_83
private theorem dual_wheel_7482_20 : block (wheelOk dualG dualD face inc) 7482 20 = true := by decide +kernel
private theorem dual_wheel_7502_21 : block (wheelOk dualG dualD face inc) 7502 21 = true := by decide +kernel
private theorem dual_wheel_7482_41 : block (wheelOk dualG dualD face inc) 7482 41 = true :=
  block_join (lo := 7482) (a := 20) (b := 21) dual_wheel_7482_20 dual_wheel_7502_21
private theorem dual_wheel_7523_21 : block (wheelOk dualG dualD face inc) 7523 21 = true := by decide +kernel
private theorem dual_wheel_7544_21 : block (wheelOk dualG dualD face inc) 7544 21 = true := by decide +kernel
private theorem dual_wheel_7523_42 : block (wheelOk dualG dualD face inc) 7523 42 = true :=
  block_join (lo := 7523) (a := 21) (b := 21) dual_wheel_7523_21 dual_wheel_7544_21
private theorem dual_wheel_7482_83 : block (wheelOk dualG dualD face inc) 7482 83 = true :=
  block_join (lo := 7482) (a := 41) (b := 42) dual_wheel_7482_41 dual_wheel_7523_42
private theorem dual_wheel_7565_21 : block (wheelOk dualG dualD face inc) 7565 21 = true := by decide +kernel
private theorem dual_wheel_7586_21 : block (wheelOk dualG dualD face inc) 7586 21 = true := by decide +kernel
private theorem dual_wheel_7565_42 : block (wheelOk dualG dualD face inc) 7565 42 = true :=
  block_join (lo := 7565) (a := 21) (b := 21) dual_wheel_7565_21 dual_wheel_7586_21
private theorem dual_wheel_7607_21 : block (wheelOk dualG dualD face inc) 7607 21 = true := by decide +kernel
private theorem dual_wheel_7628_21 : block (wheelOk dualG dualD face inc) 7628 21 = true := by decide +kernel
private theorem dual_wheel_7607_42 : block (wheelOk dualG dualD face inc) 7607 42 = true :=
  block_join (lo := 7607) (a := 21) (b := 21) dual_wheel_7607_21 dual_wheel_7628_21
private theorem dual_wheel_7565_84 : block (wheelOk dualG dualD face inc) 7565 84 = true :=
  block_join (lo := 7565) (a := 42) (b := 42) dual_wheel_7565_42 dual_wheel_7607_42
private theorem dual_wheel_7482_167 : block (wheelOk dualG dualD face inc) 7482 167 = true :=
  block_join (lo := 7482) (a := 83) (b := 84) dual_wheel_7482_83 dual_wheel_7565_84
private theorem dual_wheel_7316_333 : block (wheelOk dualG dualD face inc) 7316 333 = true :=
  block_join (lo := 7316) (a := 166) (b := 167) dual_wheel_7316_166 dual_wheel_7482_167
private theorem dual_wheel_7649_20 : block (wheelOk dualG dualD face inc) 7649 20 = true := by decide +kernel
private theorem dual_wheel_7669_21 : block (wheelOk dualG dualD face inc) 7669 21 = true := by decide +kernel
private theorem dual_wheel_7649_41 : block (wheelOk dualG dualD face inc) 7649 41 = true :=
  block_join (lo := 7649) (a := 20) (b := 21) dual_wheel_7649_20 dual_wheel_7669_21
private theorem dual_wheel_7690_21 : block (wheelOk dualG dualD face inc) 7690 21 = true := by decide +kernel
private theorem dual_wheel_7711_21 : block (wheelOk dualG dualD face inc) 7711 21 = true := by decide +kernel
private theorem dual_wheel_7690_42 : block (wheelOk dualG dualD face inc) 7690 42 = true :=
  block_join (lo := 7690) (a := 21) (b := 21) dual_wheel_7690_21 dual_wheel_7711_21
private theorem dual_wheel_7649_83 : block (wheelOk dualG dualD face inc) 7649 83 = true :=
  block_join (lo := 7649) (a := 41) (b := 42) dual_wheel_7649_41 dual_wheel_7690_42
private theorem dual_wheel_7732_20 : block (wheelOk dualG dualD face inc) 7732 20 = true := by decide +kernel
private theorem dual_wheel_7752_21 : block (wheelOk dualG dualD face inc) 7752 21 = true := by decide +kernel
private theorem dual_wheel_7732_41 : block (wheelOk dualG dualD face inc) 7732 41 = true :=
  block_join (lo := 7732) (a := 20) (b := 21) dual_wheel_7732_20 dual_wheel_7752_21
private theorem dual_wheel_7773_21 : block (wheelOk dualG dualD face inc) 7773 21 = true := by decide +kernel
private theorem dual_wheel_7794_21 : block (wheelOk dualG dualD face inc) 7794 21 = true := by decide +kernel
private theorem dual_wheel_7773_42 : block (wheelOk dualG dualD face inc) 7773 42 = true :=
  block_join (lo := 7773) (a := 21) (b := 21) dual_wheel_7773_21 dual_wheel_7794_21
private theorem dual_wheel_7732_83 : block (wheelOk dualG dualD face inc) 7732 83 = true :=
  block_join (lo := 7732) (a := 41) (b := 42) dual_wheel_7732_41 dual_wheel_7773_42
private theorem dual_wheel_7649_166 : block (wheelOk dualG dualD face inc) 7649 166 = true :=
  block_join (lo := 7649) (a := 83) (b := 83) dual_wheel_7649_83 dual_wheel_7732_83
private theorem dual_wheel_7815_20 : block (wheelOk dualG dualD face inc) 7815 20 = true := by decide +kernel
private theorem dual_wheel_7835_21 : block (wheelOk dualG dualD face inc) 7835 21 = true := by decide +kernel
private theorem dual_wheel_7815_41 : block (wheelOk dualG dualD face inc) 7815 41 = true :=
  block_join (lo := 7815) (a := 20) (b := 21) dual_wheel_7815_20 dual_wheel_7835_21
private theorem dual_wheel_7856_21 : block (wheelOk dualG dualD face inc) 7856 21 = true := by decide +kernel
private theorem dual_wheel_7877_21 : block (wheelOk dualG dualD face inc) 7877 21 = true := by decide +kernel
private theorem dual_wheel_7856_42 : block (wheelOk dualG dualD face inc) 7856 42 = true :=
  block_join (lo := 7856) (a := 21) (b := 21) dual_wheel_7856_21 dual_wheel_7877_21
private theorem dual_wheel_7815_83 : block (wheelOk dualG dualD face inc) 7815 83 = true :=
  block_join (lo := 7815) (a := 41) (b := 42) dual_wheel_7815_41 dual_wheel_7856_42
private theorem dual_wheel_7898_21 : block (wheelOk dualG dualD face inc) 7898 21 = true := by decide +kernel
private theorem dual_wheel_7919_21 : block (wheelOk dualG dualD face inc) 7919 21 = true := by decide +kernel
private theorem dual_wheel_7898_42 : block (wheelOk dualG dualD face inc) 7898 42 = true :=
  block_join (lo := 7898) (a := 21) (b := 21) dual_wheel_7898_21 dual_wheel_7919_21
private theorem dual_wheel_7940_21 : block (wheelOk dualG dualD face inc) 7940 21 = true := by decide +kernel
private theorem dual_wheel_7961_21 : block (wheelOk dualG dualD face inc) 7961 21 = true := by decide +kernel
private theorem dual_wheel_7940_42 : block (wheelOk dualG dualD face inc) 7940 42 = true :=
  block_join (lo := 7940) (a := 21) (b := 21) dual_wheel_7940_21 dual_wheel_7961_21
private theorem dual_wheel_7898_84 : block (wheelOk dualG dualD face inc) 7898 84 = true :=
  block_join (lo := 7898) (a := 42) (b := 42) dual_wheel_7898_42 dual_wheel_7940_42
private theorem dual_wheel_7815_167 : block (wheelOk dualG dualD face inc) 7815 167 = true :=
  block_join (lo := 7815) (a := 83) (b := 84) dual_wheel_7815_83 dual_wheel_7898_84
private theorem dual_wheel_7649_333 : block (wheelOk dualG dualD face inc) 7649 333 = true :=
  block_join (lo := 7649) (a := 166) (b := 167) dual_wheel_7649_166 dual_wheel_7815_167
private theorem dual_wheel_7316_666 : block (wheelOk dualG dualD face inc) 7316 666 = true :=
  block_join (lo := 7316) (a := 333) (b := 333) dual_wheel_7316_333 dual_wheel_7649_333
private theorem dual_wheel_6651_1331 : block (wheelOk dualG dualD face inc) 6651 1331 = true :=
  block_join (lo := 6651) (a := 665) (b := 666) dual_wheel_6651_665 dual_wheel_7316_666
private theorem dual_wheel_5321_2661 : block (wheelOk dualG dualD face inc) 5321 2661 = true :=
  block_join (lo := 5321) (a := 1330) (b := 1331) dual_wheel_5321_1330 dual_wheel_6651_1331
private theorem dual_wheel_7982_20 : block (wheelOk dualG dualD face inc) 7982 20 = true := by decide +kernel
private theorem dual_wheel_8002_21 : block (wheelOk dualG dualD face inc) 8002 21 = true := by decide +kernel
private theorem dual_wheel_7982_41 : block (wheelOk dualG dualD face inc) 7982 41 = true :=
  block_join (lo := 7982) (a := 20) (b := 21) dual_wheel_7982_20 dual_wheel_8002_21
private theorem dual_wheel_8023_21 : block (wheelOk dualG dualD face inc) 8023 21 = true := by decide +kernel
private theorem dual_wheel_8044_21 : block (wheelOk dualG dualD face inc) 8044 21 = true := by decide +kernel
private theorem dual_wheel_8023_42 : block (wheelOk dualG dualD face inc) 8023 42 = true :=
  block_join (lo := 8023) (a := 21) (b := 21) dual_wheel_8023_21 dual_wheel_8044_21
private theorem dual_wheel_7982_83 : block (wheelOk dualG dualD face inc) 7982 83 = true :=
  block_join (lo := 7982) (a := 41) (b := 42) dual_wheel_7982_41 dual_wheel_8023_42
private theorem dual_wheel_8065_20 : block (wheelOk dualG dualD face inc) 8065 20 = true := by decide +kernel
private theorem dual_wheel_8085_21 : block (wheelOk dualG dualD face inc) 8085 21 = true := by decide +kernel
private theorem dual_wheel_8065_41 : block (wheelOk dualG dualD face inc) 8065 41 = true :=
  block_join (lo := 8065) (a := 20) (b := 21) dual_wheel_8065_20 dual_wheel_8085_21
private theorem dual_wheel_8106_21 : block (wheelOk dualG dualD face inc) 8106 21 = true := by decide +kernel
private theorem dual_wheel_8127_21 : block (wheelOk dualG dualD face inc) 8127 21 = true := by decide +kernel
private theorem dual_wheel_8106_42 : block (wheelOk dualG dualD face inc) 8106 42 = true :=
  block_join (lo := 8106) (a := 21) (b := 21) dual_wheel_8106_21 dual_wheel_8127_21
private theorem dual_wheel_8065_83 : block (wheelOk dualG dualD face inc) 8065 83 = true :=
  block_join (lo := 8065) (a := 41) (b := 42) dual_wheel_8065_41 dual_wheel_8106_42
private theorem dual_wheel_7982_166 : block (wheelOk dualG dualD face inc) 7982 166 = true :=
  block_join (lo := 7982) (a := 83) (b := 83) dual_wheel_7982_83 dual_wheel_8065_83
private theorem dual_wheel_8148_20 : block (wheelOk dualG dualD face inc) 8148 20 = true := by decide +kernel
private theorem dual_wheel_8168_21 : block (wheelOk dualG dualD face inc) 8168 21 = true := by decide +kernel
private theorem dual_wheel_8148_41 : block (wheelOk dualG dualD face inc) 8148 41 = true :=
  block_join (lo := 8148) (a := 20) (b := 21) dual_wheel_8148_20 dual_wheel_8168_21
private theorem dual_wheel_8189_21 : block (wheelOk dualG dualD face inc) 8189 21 = true := by decide +kernel
private theorem dual_wheel_8210_21 : block (wheelOk dualG dualD face inc) 8210 21 = true := by decide +kernel
private theorem dual_wheel_8189_42 : block (wheelOk dualG dualD face inc) 8189 42 = true :=
  block_join (lo := 8189) (a := 21) (b := 21) dual_wheel_8189_21 dual_wheel_8210_21
private theorem dual_wheel_8148_83 : block (wheelOk dualG dualD face inc) 8148 83 = true :=
  block_join (lo := 8148) (a := 41) (b := 42) dual_wheel_8148_41 dual_wheel_8189_42
private theorem dual_wheel_8231_20 : block (wheelOk dualG dualD face inc) 8231 20 = true := by decide +kernel
private theorem dual_wheel_8251_21 : block (wheelOk dualG dualD face inc) 8251 21 = true := by decide +kernel
private theorem dual_wheel_8231_41 : block (wheelOk dualG dualD face inc) 8231 41 = true :=
  block_join (lo := 8231) (a := 20) (b := 21) dual_wheel_8231_20 dual_wheel_8251_21
private theorem dual_wheel_8272_21 : block (wheelOk dualG dualD face inc) 8272 21 = true := by decide +kernel
private theorem dual_wheel_8293_21 : block (wheelOk dualG dualD face inc) 8293 21 = true := by decide +kernel
private theorem dual_wheel_8272_42 : block (wheelOk dualG dualD face inc) 8272 42 = true :=
  block_join (lo := 8272) (a := 21) (b := 21) dual_wheel_8272_21 dual_wheel_8293_21
private theorem dual_wheel_8231_83 : block (wheelOk dualG dualD face inc) 8231 83 = true :=
  block_join (lo := 8231) (a := 41) (b := 42) dual_wheel_8231_41 dual_wheel_8272_42
private theorem dual_wheel_8148_166 : block (wheelOk dualG dualD face inc) 8148 166 = true :=
  block_join (lo := 8148) (a := 83) (b := 83) dual_wheel_8148_83 dual_wheel_8231_83
private theorem dual_wheel_7982_332 : block (wheelOk dualG dualD face inc) 7982 332 = true :=
  block_join (lo := 7982) (a := 166) (b := 166) dual_wheel_7982_166 dual_wheel_8148_166
private theorem dual_wheel_8314_20 : block (wheelOk dualG dualD face inc) 8314 20 = true := by decide +kernel
private theorem dual_wheel_8334_21 : block (wheelOk dualG dualD face inc) 8334 21 = true := by decide +kernel
private theorem dual_wheel_8314_41 : block (wheelOk dualG dualD face inc) 8314 41 = true :=
  block_join (lo := 8314) (a := 20) (b := 21) dual_wheel_8314_20 dual_wheel_8334_21
private theorem dual_wheel_8355_21 : block (wheelOk dualG dualD face inc) 8355 21 = true := by decide +kernel
private theorem dual_wheel_8376_21 : block (wheelOk dualG dualD face inc) 8376 21 = true := by decide +kernel
private theorem dual_wheel_8355_42 : block (wheelOk dualG dualD face inc) 8355 42 = true :=
  block_join (lo := 8355) (a := 21) (b := 21) dual_wheel_8355_21 dual_wheel_8376_21
private theorem dual_wheel_8314_83 : block (wheelOk dualG dualD face inc) 8314 83 = true :=
  block_join (lo := 8314) (a := 41) (b := 42) dual_wheel_8314_41 dual_wheel_8355_42
private theorem dual_wheel_8397_20 : block (wheelOk dualG dualD face inc) 8397 20 = true := by decide +kernel
private theorem dual_wheel_8417_21 : block (wheelOk dualG dualD face inc) 8417 21 = true := by decide +kernel
private theorem dual_wheel_8397_41 : block (wheelOk dualG dualD face inc) 8397 41 = true :=
  block_join (lo := 8397) (a := 20) (b := 21) dual_wheel_8397_20 dual_wheel_8417_21
private theorem dual_wheel_8438_21 : block (wheelOk dualG dualD face inc) 8438 21 = true := by decide +kernel
private theorem dual_wheel_8459_21 : block (wheelOk dualG dualD face inc) 8459 21 = true := by decide +kernel
private theorem dual_wheel_8438_42 : block (wheelOk dualG dualD face inc) 8438 42 = true :=
  block_join (lo := 8438) (a := 21) (b := 21) dual_wheel_8438_21 dual_wheel_8459_21
private theorem dual_wheel_8397_83 : block (wheelOk dualG dualD face inc) 8397 83 = true :=
  block_join (lo := 8397) (a := 41) (b := 42) dual_wheel_8397_41 dual_wheel_8438_42
private theorem dual_wheel_8314_166 : block (wheelOk dualG dualD face inc) 8314 166 = true :=
  block_join (lo := 8314) (a := 83) (b := 83) dual_wheel_8314_83 dual_wheel_8397_83
private theorem dual_wheel_8480_20 : block (wheelOk dualG dualD face inc) 8480 20 = true := by decide +kernel
private theorem dual_wheel_8500_21 : block (wheelOk dualG dualD face inc) 8500 21 = true := by decide +kernel
private theorem dual_wheel_8480_41 : block (wheelOk dualG dualD face inc) 8480 41 = true :=
  block_join (lo := 8480) (a := 20) (b := 21) dual_wheel_8480_20 dual_wheel_8500_21
private theorem dual_wheel_8521_21 : block (wheelOk dualG dualD face inc) 8521 21 = true := by decide +kernel
private theorem dual_wheel_8542_21 : block (wheelOk dualG dualD face inc) 8542 21 = true := by decide +kernel
private theorem dual_wheel_8521_42 : block (wheelOk dualG dualD face inc) 8521 42 = true :=
  block_join (lo := 8521) (a := 21) (b := 21) dual_wheel_8521_21 dual_wheel_8542_21
private theorem dual_wheel_8480_83 : block (wheelOk dualG dualD face inc) 8480 83 = true :=
  block_join (lo := 8480) (a := 41) (b := 42) dual_wheel_8480_41 dual_wheel_8521_42
private theorem dual_wheel_8563_21 : block (wheelOk dualG dualD face inc) 8563 21 = true := by decide +kernel
private theorem dual_wheel_8584_21 : block (wheelOk dualG dualD face inc) 8584 21 = true := by decide +kernel
private theorem dual_wheel_8563_42 : block (wheelOk dualG dualD face inc) 8563 42 = true :=
  block_join (lo := 8563) (a := 21) (b := 21) dual_wheel_8563_21 dual_wheel_8584_21
private theorem dual_wheel_8605_21 : block (wheelOk dualG dualD face inc) 8605 21 = true := by decide +kernel
private theorem dual_wheel_8626_21 : block (wheelOk dualG dualD face inc) 8626 21 = true := by decide +kernel
private theorem dual_wheel_8605_42 : block (wheelOk dualG dualD face inc) 8605 42 = true :=
  block_join (lo := 8605) (a := 21) (b := 21) dual_wheel_8605_21 dual_wheel_8626_21
private theorem dual_wheel_8563_84 : block (wheelOk dualG dualD face inc) 8563 84 = true :=
  block_join (lo := 8563) (a := 42) (b := 42) dual_wheel_8563_42 dual_wheel_8605_42
private theorem dual_wheel_8480_167 : block (wheelOk dualG dualD face inc) 8480 167 = true :=
  block_join (lo := 8480) (a := 83) (b := 84) dual_wheel_8480_83 dual_wheel_8563_84
private theorem dual_wheel_8314_333 : block (wheelOk dualG dualD face inc) 8314 333 = true :=
  block_join (lo := 8314) (a := 166) (b := 167) dual_wheel_8314_166 dual_wheel_8480_167
private theorem dual_wheel_7982_665 : block (wheelOk dualG dualD face inc) 7982 665 = true :=
  block_join (lo := 7982) (a := 332) (b := 333) dual_wheel_7982_332 dual_wheel_8314_333
private theorem dual_wheel_8647_20 : block (wheelOk dualG dualD face inc) 8647 20 = true := by decide +kernel
private theorem dual_wheel_8667_21 : block (wheelOk dualG dualD face inc) 8667 21 = true := by decide +kernel
private theorem dual_wheel_8647_41 : block (wheelOk dualG dualD face inc) 8647 41 = true :=
  block_join (lo := 8647) (a := 20) (b := 21) dual_wheel_8647_20 dual_wheel_8667_21
private theorem dual_wheel_8688_21 : block (wheelOk dualG dualD face inc) 8688 21 = true := by decide +kernel
private theorem dual_wheel_8709_21 : block (wheelOk dualG dualD face inc) 8709 21 = true := by decide +kernel
private theorem dual_wheel_8688_42 : block (wheelOk dualG dualD face inc) 8688 42 = true :=
  block_join (lo := 8688) (a := 21) (b := 21) dual_wheel_8688_21 dual_wheel_8709_21
private theorem dual_wheel_8647_83 : block (wheelOk dualG dualD face inc) 8647 83 = true :=
  block_join (lo := 8647) (a := 41) (b := 42) dual_wheel_8647_41 dual_wheel_8688_42
private theorem dual_wheel_8730_20 : block (wheelOk dualG dualD face inc) 8730 20 = true := by decide +kernel
private theorem dual_wheel_8750_21 : block (wheelOk dualG dualD face inc) 8750 21 = true := by decide +kernel
private theorem dual_wheel_8730_41 : block (wheelOk dualG dualD face inc) 8730 41 = true :=
  block_join (lo := 8730) (a := 20) (b := 21) dual_wheel_8730_20 dual_wheel_8750_21
private theorem dual_wheel_8771_21 : block (wheelOk dualG dualD face inc) 8771 21 = true := by decide +kernel
private theorem dual_wheel_8792_21 : block (wheelOk dualG dualD face inc) 8792 21 = true := by decide +kernel
private theorem dual_wheel_8771_42 : block (wheelOk dualG dualD face inc) 8771 42 = true :=
  block_join (lo := 8771) (a := 21) (b := 21) dual_wheel_8771_21 dual_wheel_8792_21
private theorem dual_wheel_8730_83 : block (wheelOk dualG dualD face inc) 8730 83 = true :=
  block_join (lo := 8730) (a := 41) (b := 42) dual_wheel_8730_41 dual_wheel_8771_42
private theorem dual_wheel_8647_166 : block (wheelOk dualG dualD face inc) 8647 166 = true :=
  block_join (lo := 8647) (a := 83) (b := 83) dual_wheel_8647_83 dual_wheel_8730_83
private theorem dual_wheel_8813_20 : block (wheelOk dualG dualD face inc) 8813 20 = true := by decide +kernel
private theorem dual_wheel_8833_21 : block (wheelOk dualG dualD face inc) 8833 21 = true := by decide +kernel
private theorem dual_wheel_8813_41 : block (wheelOk dualG dualD face inc) 8813 41 = true :=
  block_join (lo := 8813) (a := 20) (b := 21) dual_wheel_8813_20 dual_wheel_8833_21
private theorem dual_wheel_8854_21 : block (wheelOk dualG dualD face inc) 8854 21 = true := by decide +kernel
private theorem dual_wheel_8875_21 : block (wheelOk dualG dualD face inc) 8875 21 = true := by decide +kernel
private theorem dual_wheel_8854_42 : block (wheelOk dualG dualD face inc) 8854 42 = true :=
  block_join (lo := 8854) (a := 21) (b := 21) dual_wheel_8854_21 dual_wheel_8875_21
private theorem dual_wheel_8813_83 : block (wheelOk dualG dualD face inc) 8813 83 = true :=
  block_join (lo := 8813) (a := 41) (b := 42) dual_wheel_8813_41 dual_wheel_8854_42
private theorem dual_wheel_8896_20 : block (wheelOk dualG dualD face inc) 8896 20 = true := by decide +kernel
private theorem dual_wheel_8916_21 : block (wheelOk dualG dualD face inc) 8916 21 = true := by decide +kernel
private theorem dual_wheel_8896_41 : block (wheelOk dualG dualD face inc) 8896 41 = true :=
  block_join (lo := 8896) (a := 20) (b := 21) dual_wheel_8896_20 dual_wheel_8916_21
private theorem dual_wheel_8937_21 : block (wheelOk dualG dualD face inc) 8937 21 = true := by decide +kernel
private theorem dual_wheel_8958_21 : block (wheelOk dualG dualD face inc) 8958 21 = true := by decide +kernel
private theorem dual_wheel_8937_42 : block (wheelOk dualG dualD face inc) 8937 42 = true :=
  block_join (lo := 8937) (a := 21) (b := 21) dual_wheel_8937_21 dual_wheel_8958_21
private theorem dual_wheel_8896_83 : block (wheelOk dualG dualD face inc) 8896 83 = true :=
  block_join (lo := 8896) (a := 41) (b := 42) dual_wheel_8896_41 dual_wheel_8937_42
private theorem dual_wheel_8813_166 : block (wheelOk dualG dualD face inc) 8813 166 = true :=
  block_join (lo := 8813) (a := 83) (b := 83) dual_wheel_8813_83 dual_wheel_8896_83
private theorem dual_wheel_8647_332 : block (wheelOk dualG dualD face inc) 8647 332 = true :=
  block_join (lo := 8647) (a := 166) (b := 166) dual_wheel_8647_166 dual_wheel_8813_166
private theorem dual_wheel_8979_20 : block (wheelOk dualG dualD face inc) 8979 20 = true := by decide +kernel
private theorem dual_wheel_8999_21 : block (wheelOk dualG dualD face inc) 8999 21 = true := by decide +kernel
private theorem dual_wheel_8979_41 : block (wheelOk dualG dualD face inc) 8979 41 = true :=
  block_join (lo := 8979) (a := 20) (b := 21) dual_wheel_8979_20 dual_wheel_8999_21
private theorem dual_wheel_9020_21 : block (wheelOk dualG dualD face inc) 9020 21 = true := by decide +kernel
private theorem dual_wheel_9041_21 : block (wheelOk dualG dualD face inc) 9041 21 = true := by decide +kernel
private theorem dual_wheel_9020_42 : block (wheelOk dualG dualD face inc) 9020 42 = true :=
  block_join (lo := 9020) (a := 21) (b := 21) dual_wheel_9020_21 dual_wheel_9041_21
private theorem dual_wheel_8979_83 : block (wheelOk dualG dualD face inc) 8979 83 = true :=
  block_join (lo := 8979) (a := 41) (b := 42) dual_wheel_8979_41 dual_wheel_9020_42
private theorem dual_wheel_9062_20 : block (wheelOk dualG dualD face inc) 9062 20 = true := by decide +kernel
private theorem dual_wheel_9082_21 : block (wheelOk dualG dualD face inc) 9082 21 = true := by decide +kernel
private theorem dual_wheel_9062_41 : block (wheelOk dualG dualD face inc) 9062 41 = true :=
  block_join (lo := 9062) (a := 20) (b := 21) dual_wheel_9062_20 dual_wheel_9082_21
private theorem dual_wheel_9103_21 : block (wheelOk dualG dualD face inc) 9103 21 = true := by decide +kernel
private theorem dual_wheel_9124_21 : block (wheelOk dualG dualD face inc) 9124 21 = true := by decide +kernel
private theorem dual_wheel_9103_42 : block (wheelOk dualG dualD face inc) 9103 42 = true :=
  block_join (lo := 9103) (a := 21) (b := 21) dual_wheel_9103_21 dual_wheel_9124_21
private theorem dual_wheel_9062_83 : block (wheelOk dualG dualD face inc) 9062 83 = true :=
  block_join (lo := 9062) (a := 41) (b := 42) dual_wheel_9062_41 dual_wheel_9103_42
private theorem dual_wheel_8979_166 : block (wheelOk dualG dualD face inc) 8979 166 = true :=
  block_join (lo := 8979) (a := 83) (b := 83) dual_wheel_8979_83 dual_wheel_9062_83
private theorem dual_wheel_9145_20 : block (wheelOk dualG dualD face inc) 9145 20 = true := by decide +kernel
private theorem dual_wheel_9165_21 : block (wheelOk dualG dualD face inc) 9165 21 = true := by decide +kernel
private theorem dual_wheel_9145_41 : block (wheelOk dualG dualD face inc) 9145 41 = true :=
  block_join (lo := 9145) (a := 20) (b := 21) dual_wheel_9145_20 dual_wheel_9165_21
private theorem dual_wheel_9186_21 : block (wheelOk dualG dualD face inc) 9186 21 = true := by decide +kernel
private theorem dual_wheel_9207_21 : block (wheelOk dualG dualD face inc) 9207 21 = true := by decide +kernel
private theorem dual_wheel_9186_42 : block (wheelOk dualG dualD face inc) 9186 42 = true :=
  block_join (lo := 9186) (a := 21) (b := 21) dual_wheel_9186_21 dual_wheel_9207_21
private theorem dual_wheel_9145_83 : block (wheelOk dualG dualD face inc) 9145 83 = true :=
  block_join (lo := 9145) (a := 41) (b := 42) dual_wheel_9145_41 dual_wheel_9186_42
private theorem dual_wheel_9228_21 : block (wheelOk dualG dualD face inc) 9228 21 = true := by decide +kernel
private theorem dual_wheel_9249_21 : block (wheelOk dualG dualD face inc) 9249 21 = true := by decide +kernel
private theorem dual_wheel_9228_42 : block (wheelOk dualG dualD face inc) 9228 42 = true :=
  block_join (lo := 9228) (a := 21) (b := 21) dual_wheel_9228_21 dual_wheel_9249_21
private theorem dual_wheel_9270_21 : block (wheelOk dualG dualD face inc) 9270 21 = true := by decide +kernel
private theorem dual_wheel_9291_21 : block (wheelOk dualG dualD face inc) 9291 21 = true := by decide +kernel
private theorem dual_wheel_9270_42 : block (wheelOk dualG dualD face inc) 9270 42 = true :=
  block_join (lo := 9270) (a := 21) (b := 21) dual_wheel_9270_21 dual_wheel_9291_21
private theorem dual_wheel_9228_84 : block (wheelOk dualG dualD face inc) 9228 84 = true :=
  block_join (lo := 9228) (a := 42) (b := 42) dual_wheel_9228_42 dual_wheel_9270_42
private theorem dual_wheel_9145_167 : block (wheelOk dualG dualD face inc) 9145 167 = true :=
  block_join (lo := 9145) (a := 83) (b := 84) dual_wheel_9145_83 dual_wheel_9228_84
private theorem dual_wheel_8979_333 : block (wheelOk dualG dualD face inc) 8979 333 = true :=
  block_join (lo := 8979) (a := 166) (b := 167) dual_wheel_8979_166 dual_wheel_9145_167
private theorem dual_wheel_8647_665 : block (wheelOk dualG dualD face inc) 8647 665 = true :=
  block_join (lo := 8647) (a := 332) (b := 333) dual_wheel_8647_332 dual_wheel_8979_333
private theorem dual_wheel_7982_1330 : block (wheelOk dualG dualD face inc) 7982 1330 = true :=
  block_join (lo := 7982) (a := 665) (b := 665) dual_wheel_7982_665 dual_wheel_8647_665
private theorem dual_wheel_9312_20 : block (wheelOk dualG dualD face inc) 9312 20 = true := by decide +kernel
private theorem dual_wheel_9332_21 : block (wheelOk dualG dualD face inc) 9332 21 = true := by decide +kernel
private theorem dual_wheel_9312_41 : block (wheelOk dualG dualD face inc) 9312 41 = true :=
  block_join (lo := 9312) (a := 20) (b := 21) dual_wheel_9312_20 dual_wheel_9332_21
private theorem dual_wheel_9353_21 : block (wheelOk dualG dualD face inc) 9353 21 = true := by decide +kernel
private theorem dual_wheel_9374_21 : block (wheelOk dualG dualD face inc) 9374 21 = true := by decide +kernel
private theorem dual_wheel_9353_42 : block (wheelOk dualG dualD face inc) 9353 42 = true :=
  block_join (lo := 9353) (a := 21) (b := 21) dual_wheel_9353_21 dual_wheel_9374_21
private theorem dual_wheel_9312_83 : block (wheelOk dualG dualD face inc) 9312 83 = true :=
  block_join (lo := 9312) (a := 41) (b := 42) dual_wheel_9312_41 dual_wheel_9353_42
private theorem dual_wheel_9395_20 : block (wheelOk dualG dualD face inc) 9395 20 = true := by decide +kernel
private theorem dual_wheel_9415_21 : block (wheelOk dualG dualD face inc) 9415 21 = true := by decide +kernel
private theorem dual_wheel_9395_41 : block (wheelOk dualG dualD face inc) 9395 41 = true :=
  block_join (lo := 9395) (a := 20) (b := 21) dual_wheel_9395_20 dual_wheel_9415_21
private theorem dual_wheel_9436_21 : block (wheelOk dualG dualD face inc) 9436 21 = true := by decide +kernel
private theorem dual_wheel_9457_21 : block (wheelOk dualG dualD face inc) 9457 21 = true := by decide +kernel
private theorem dual_wheel_9436_42 : block (wheelOk dualG dualD face inc) 9436 42 = true :=
  block_join (lo := 9436) (a := 21) (b := 21) dual_wheel_9436_21 dual_wheel_9457_21
private theorem dual_wheel_9395_83 : block (wheelOk dualG dualD face inc) 9395 83 = true :=
  block_join (lo := 9395) (a := 41) (b := 42) dual_wheel_9395_41 dual_wheel_9436_42
private theorem dual_wheel_9312_166 : block (wheelOk dualG dualD face inc) 9312 166 = true :=
  block_join (lo := 9312) (a := 83) (b := 83) dual_wheel_9312_83 dual_wheel_9395_83
private theorem dual_wheel_9478_20 : block (wheelOk dualG dualD face inc) 9478 20 = true := by decide +kernel
private theorem dual_wheel_9498_21 : block (wheelOk dualG dualD face inc) 9498 21 = true := by decide +kernel
private theorem dual_wheel_9478_41 : block (wheelOk dualG dualD face inc) 9478 41 = true :=
  block_join (lo := 9478) (a := 20) (b := 21) dual_wheel_9478_20 dual_wheel_9498_21
private theorem dual_wheel_9519_21 : block (wheelOk dualG dualD face inc) 9519 21 = true := by decide +kernel
private theorem dual_wheel_9540_21 : block (wheelOk dualG dualD face inc) 9540 21 = true := by decide +kernel
private theorem dual_wheel_9519_42 : block (wheelOk dualG dualD face inc) 9519 42 = true :=
  block_join (lo := 9519) (a := 21) (b := 21) dual_wheel_9519_21 dual_wheel_9540_21
private theorem dual_wheel_9478_83 : block (wheelOk dualG dualD face inc) 9478 83 = true :=
  block_join (lo := 9478) (a := 41) (b := 42) dual_wheel_9478_41 dual_wheel_9519_42
private theorem dual_wheel_9561_20 : block (wheelOk dualG dualD face inc) 9561 20 = true := by decide +kernel
private theorem dual_wheel_9581_21 : block (wheelOk dualG dualD face inc) 9581 21 = true := by decide +kernel
private theorem dual_wheel_9561_41 : block (wheelOk dualG dualD face inc) 9561 41 = true :=
  block_join (lo := 9561) (a := 20) (b := 21) dual_wheel_9561_20 dual_wheel_9581_21
private theorem dual_wheel_9602_21 : block (wheelOk dualG dualD face inc) 9602 21 = true := by decide +kernel
private theorem dual_wheel_9623_21 : block (wheelOk dualG dualD face inc) 9623 21 = true := by decide +kernel
private theorem dual_wheel_9602_42 : block (wheelOk dualG dualD face inc) 9602 42 = true :=
  block_join (lo := 9602) (a := 21) (b := 21) dual_wheel_9602_21 dual_wheel_9623_21
private theorem dual_wheel_9561_83 : block (wheelOk dualG dualD face inc) 9561 83 = true :=
  block_join (lo := 9561) (a := 41) (b := 42) dual_wheel_9561_41 dual_wheel_9602_42
private theorem dual_wheel_9478_166 : block (wheelOk dualG dualD face inc) 9478 166 = true :=
  block_join (lo := 9478) (a := 83) (b := 83) dual_wheel_9478_83 dual_wheel_9561_83
private theorem dual_wheel_9312_332 : block (wheelOk dualG dualD face inc) 9312 332 = true :=
  block_join (lo := 9312) (a := 166) (b := 166) dual_wheel_9312_166 dual_wheel_9478_166
private theorem dual_wheel_9644_20 : block (wheelOk dualG dualD face inc) 9644 20 = true := by decide +kernel
private theorem dual_wheel_9664_21 : block (wheelOk dualG dualD face inc) 9664 21 = true := by decide +kernel
private theorem dual_wheel_9644_41 : block (wheelOk dualG dualD face inc) 9644 41 = true :=
  block_join (lo := 9644) (a := 20) (b := 21) dual_wheel_9644_20 dual_wheel_9664_21
private theorem dual_wheel_9685_21 : block (wheelOk dualG dualD face inc) 9685 21 = true := by decide +kernel
private theorem dual_wheel_9706_21 : block (wheelOk dualG dualD face inc) 9706 21 = true := by decide +kernel
private theorem dual_wheel_9685_42 : block (wheelOk dualG dualD face inc) 9685 42 = true :=
  block_join (lo := 9685) (a := 21) (b := 21) dual_wheel_9685_21 dual_wheel_9706_21
private theorem dual_wheel_9644_83 : block (wheelOk dualG dualD face inc) 9644 83 = true :=
  block_join (lo := 9644) (a := 41) (b := 42) dual_wheel_9644_41 dual_wheel_9685_42
private theorem dual_wheel_9727_20 : block (wheelOk dualG dualD face inc) 9727 20 = true := by decide +kernel
private theorem dual_wheel_9747_21 : block (wheelOk dualG dualD face inc) 9747 21 = true := by decide +kernel
private theorem dual_wheel_9727_41 : block (wheelOk dualG dualD face inc) 9727 41 = true :=
  block_join (lo := 9727) (a := 20) (b := 21) dual_wheel_9727_20 dual_wheel_9747_21
private theorem dual_wheel_9768_21 : block (wheelOk dualG dualD face inc) 9768 21 = true := by decide +kernel
private theorem dual_wheel_9789_21 : block (wheelOk dualG dualD face inc) 9789 21 = true := by decide +kernel
private theorem dual_wheel_9768_42 : block (wheelOk dualG dualD face inc) 9768 42 = true :=
  block_join (lo := 9768) (a := 21) (b := 21) dual_wheel_9768_21 dual_wheel_9789_21
private theorem dual_wheel_9727_83 : block (wheelOk dualG dualD face inc) 9727 83 = true :=
  block_join (lo := 9727) (a := 41) (b := 42) dual_wheel_9727_41 dual_wheel_9768_42
private theorem dual_wheel_9644_166 : block (wheelOk dualG dualD face inc) 9644 166 = true :=
  block_join (lo := 9644) (a := 83) (b := 83) dual_wheel_9644_83 dual_wheel_9727_83
private theorem dual_wheel_9810_20 : block (wheelOk dualG dualD face inc) 9810 20 = true := by decide +kernel
private theorem dual_wheel_9830_21 : block (wheelOk dualG dualD face inc) 9830 21 = true := by decide +kernel
private theorem dual_wheel_9810_41 : block (wheelOk dualG dualD face inc) 9810 41 = true :=
  block_join (lo := 9810) (a := 20) (b := 21) dual_wheel_9810_20 dual_wheel_9830_21
private theorem dual_wheel_9851_21 : block (wheelOk dualG dualD face inc) 9851 21 = true := by decide +kernel
private theorem dual_wheel_9872_21 : block (wheelOk dualG dualD face inc) 9872 21 = true := by decide +kernel
private theorem dual_wheel_9851_42 : block (wheelOk dualG dualD face inc) 9851 42 = true :=
  block_join (lo := 9851) (a := 21) (b := 21) dual_wheel_9851_21 dual_wheel_9872_21
private theorem dual_wheel_9810_83 : block (wheelOk dualG dualD face inc) 9810 83 = true :=
  block_join (lo := 9810) (a := 41) (b := 42) dual_wheel_9810_41 dual_wheel_9851_42
private theorem dual_wheel_9893_21 : block (wheelOk dualG dualD face inc) 9893 21 = true := by decide +kernel
private theorem dual_wheel_9914_21 : block (wheelOk dualG dualD face inc) 9914 21 = true := by decide +kernel
private theorem dual_wheel_9893_42 : block (wheelOk dualG dualD face inc) 9893 42 = true :=
  block_join (lo := 9893) (a := 21) (b := 21) dual_wheel_9893_21 dual_wheel_9914_21
private theorem dual_wheel_9935_21 : block (wheelOk dualG dualD face inc) 9935 21 = true := by decide +kernel
private theorem dual_wheel_9956_21 : block (wheelOk dualG dualD face inc) 9956 21 = true := by decide +kernel
private theorem dual_wheel_9935_42 : block (wheelOk dualG dualD face inc) 9935 42 = true :=
  block_join (lo := 9935) (a := 21) (b := 21) dual_wheel_9935_21 dual_wheel_9956_21
private theorem dual_wheel_9893_84 : block (wheelOk dualG dualD face inc) 9893 84 = true :=
  block_join (lo := 9893) (a := 42) (b := 42) dual_wheel_9893_42 dual_wheel_9935_42
private theorem dual_wheel_9810_167 : block (wheelOk dualG dualD face inc) 9810 167 = true :=
  block_join (lo := 9810) (a := 83) (b := 84) dual_wheel_9810_83 dual_wheel_9893_84
private theorem dual_wheel_9644_333 : block (wheelOk dualG dualD face inc) 9644 333 = true :=
  block_join (lo := 9644) (a := 166) (b := 167) dual_wheel_9644_166 dual_wheel_9810_167
private theorem dual_wheel_9312_665 : block (wheelOk dualG dualD face inc) 9312 665 = true :=
  block_join (lo := 9312) (a := 332) (b := 333) dual_wheel_9312_332 dual_wheel_9644_333
private theorem dual_wheel_9977_20 : block (wheelOk dualG dualD face inc) 9977 20 = true := by decide +kernel
private theorem dual_wheel_9997_21 : block (wheelOk dualG dualD face inc) 9997 21 = true := by decide +kernel
private theorem dual_wheel_9977_41 : block (wheelOk dualG dualD face inc) 9977 41 = true :=
  block_join (lo := 9977) (a := 20) (b := 21) dual_wheel_9977_20 dual_wheel_9997_21
private theorem dual_wheel_10018_21 : block (wheelOk dualG dualD face inc) 10018 21 = true := by decide +kernel
private theorem dual_wheel_10039_21 : block (wheelOk dualG dualD face inc) 10039 21 = true := by decide +kernel
private theorem dual_wheel_10018_42 : block (wheelOk dualG dualD face inc) 10018 42 = true :=
  block_join (lo := 10018) (a := 21) (b := 21) dual_wheel_10018_21 dual_wheel_10039_21
private theorem dual_wheel_9977_83 : block (wheelOk dualG dualD face inc) 9977 83 = true :=
  block_join (lo := 9977) (a := 41) (b := 42) dual_wheel_9977_41 dual_wheel_10018_42
private theorem dual_wheel_10060_20 : block (wheelOk dualG dualD face inc) 10060 20 = true := by decide +kernel
private theorem dual_wheel_10080_21 : block (wheelOk dualG dualD face inc) 10080 21 = true := by decide +kernel
private theorem dual_wheel_10060_41 : block (wheelOk dualG dualD face inc) 10060 41 = true :=
  block_join (lo := 10060) (a := 20) (b := 21) dual_wheel_10060_20 dual_wheel_10080_21
private theorem dual_wheel_10101_21 : block (wheelOk dualG dualD face inc) 10101 21 = true := by decide +kernel
private theorem dual_wheel_10122_21 : block (wheelOk dualG dualD face inc) 10122 21 = true := by decide +kernel
private theorem dual_wheel_10101_42 : block (wheelOk dualG dualD face inc) 10101 42 = true :=
  block_join (lo := 10101) (a := 21) (b := 21) dual_wheel_10101_21 dual_wheel_10122_21
private theorem dual_wheel_10060_83 : block (wheelOk dualG dualD face inc) 10060 83 = true :=
  block_join (lo := 10060) (a := 41) (b := 42) dual_wheel_10060_41 dual_wheel_10101_42
private theorem dual_wheel_9977_166 : block (wheelOk dualG dualD face inc) 9977 166 = true :=
  block_join (lo := 9977) (a := 83) (b := 83) dual_wheel_9977_83 dual_wheel_10060_83
private theorem dual_wheel_10143_20 : block (wheelOk dualG dualD face inc) 10143 20 = true := by decide +kernel
private theorem dual_wheel_10163_21 : block (wheelOk dualG dualD face inc) 10163 21 = true := by decide +kernel
private theorem dual_wheel_10143_41 : block (wheelOk dualG dualD face inc) 10143 41 = true :=
  block_join (lo := 10143) (a := 20) (b := 21) dual_wheel_10143_20 dual_wheel_10163_21
private theorem dual_wheel_10184_21 : block (wheelOk dualG dualD face inc) 10184 21 = true := by decide +kernel
private theorem dual_wheel_10205_21 : block (wheelOk dualG dualD face inc) 10205 21 = true := by decide +kernel
private theorem dual_wheel_10184_42 : block (wheelOk dualG dualD face inc) 10184 42 = true :=
  block_join (lo := 10184) (a := 21) (b := 21) dual_wheel_10184_21 dual_wheel_10205_21
private theorem dual_wheel_10143_83 : block (wheelOk dualG dualD face inc) 10143 83 = true :=
  block_join (lo := 10143) (a := 41) (b := 42) dual_wheel_10143_41 dual_wheel_10184_42
private theorem dual_wheel_10226_21 : block (wheelOk dualG dualD face inc) 10226 21 = true := by decide +kernel
private theorem dual_wheel_10247_21 : block (wheelOk dualG dualD face inc) 10247 21 = true := by decide +kernel
private theorem dual_wheel_10226_42 : block (wheelOk dualG dualD face inc) 10226 42 = true :=
  block_join (lo := 10226) (a := 21) (b := 21) dual_wheel_10226_21 dual_wheel_10247_21
private theorem dual_wheel_10268_21 : block (wheelOk dualG dualD face inc) 10268 21 = true := by decide +kernel
private theorem dual_wheel_10289_21 : block (wheelOk dualG dualD face inc) 10289 21 = true := by decide +kernel
private theorem dual_wheel_10268_42 : block (wheelOk dualG dualD face inc) 10268 42 = true :=
  block_join (lo := 10268) (a := 21) (b := 21) dual_wheel_10268_21 dual_wheel_10289_21
private theorem dual_wheel_10226_84 : block (wheelOk dualG dualD face inc) 10226 84 = true :=
  block_join (lo := 10226) (a := 42) (b := 42) dual_wheel_10226_42 dual_wheel_10268_42
private theorem dual_wheel_10143_167 : block (wheelOk dualG dualD face inc) 10143 167 = true :=
  block_join (lo := 10143) (a := 83) (b := 84) dual_wheel_10143_83 dual_wheel_10226_84
private theorem dual_wheel_9977_333 : block (wheelOk dualG dualD face inc) 9977 333 = true :=
  block_join (lo := 9977) (a := 166) (b := 167) dual_wheel_9977_166 dual_wheel_10143_167
private theorem dual_wheel_10310_20 : block (wheelOk dualG dualD face inc) 10310 20 = true := by decide +kernel
private theorem dual_wheel_10330_21 : block (wheelOk dualG dualD face inc) 10330 21 = true := by decide +kernel
private theorem dual_wheel_10310_41 : block (wheelOk dualG dualD face inc) 10310 41 = true :=
  block_join (lo := 10310) (a := 20) (b := 21) dual_wheel_10310_20 dual_wheel_10330_21
private theorem dual_wheel_10351_21 : block (wheelOk dualG dualD face inc) 10351 21 = true := by decide +kernel
private theorem dual_wheel_10372_21 : block (wheelOk dualG dualD face inc) 10372 21 = true := by decide +kernel
private theorem dual_wheel_10351_42 : block (wheelOk dualG dualD face inc) 10351 42 = true :=
  block_join (lo := 10351) (a := 21) (b := 21) dual_wheel_10351_21 dual_wheel_10372_21
private theorem dual_wheel_10310_83 : block (wheelOk dualG dualD face inc) 10310 83 = true :=
  block_join (lo := 10310) (a := 41) (b := 42) dual_wheel_10310_41 dual_wheel_10351_42
private theorem dual_wheel_10393_20 : block (wheelOk dualG dualD face inc) 10393 20 = true := by decide +kernel
private theorem dual_wheel_10413_21 : block (wheelOk dualG dualD face inc) 10413 21 = true := by decide +kernel
private theorem dual_wheel_10393_41 : block (wheelOk dualG dualD face inc) 10393 41 = true :=
  block_join (lo := 10393) (a := 20) (b := 21) dual_wheel_10393_20 dual_wheel_10413_21
private theorem dual_wheel_10434_21 : block (wheelOk dualG dualD face inc) 10434 21 = true := by decide +kernel
private theorem dual_wheel_10455_21 : block (wheelOk dualG dualD face inc) 10455 21 = true := by decide +kernel
private theorem dual_wheel_10434_42 : block (wheelOk dualG dualD face inc) 10434 42 = true :=
  block_join (lo := 10434) (a := 21) (b := 21) dual_wheel_10434_21 dual_wheel_10455_21
private theorem dual_wheel_10393_83 : block (wheelOk dualG dualD face inc) 10393 83 = true :=
  block_join (lo := 10393) (a := 41) (b := 42) dual_wheel_10393_41 dual_wheel_10434_42
private theorem dual_wheel_10310_166 : block (wheelOk dualG dualD face inc) 10310 166 = true :=
  block_join (lo := 10310) (a := 83) (b := 83) dual_wheel_10310_83 dual_wheel_10393_83
private theorem dual_wheel_10476_20 : block (wheelOk dualG dualD face inc) 10476 20 = true := by decide +kernel
private theorem dual_wheel_10496_21 : block (wheelOk dualG dualD face inc) 10496 21 = true := by decide +kernel
private theorem dual_wheel_10476_41 : block (wheelOk dualG dualD face inc) 10476 41 = true :=
  block_join (lo := 10476) (a := 20) (b := 21) dual_wheel_10476_20 dual_wheel_10496_21
private theorem dual_wheel_10517_21 : block (wheelOk dualG dualD face inc) 10517 21 = true := by decide +kernel
private theorem dual_wheel_10538_21 : block (wheelOk dualG dualD face inc) 10538 21 = true := by decide +kernel
private theorem dual_wheel_10517_42 : block (wheelOk dualG dualD face inc) 10517 42 = true :=
  block_join (lo := 10517) (a := 21) (b := 21) dual_wheel_10517_21 dual_wheel_10538_21
private theorem dual_wheel_10476_83 : block (wheelOk dualG dualD face inc) 10476 83 = true :=
  block_join (lo := 10476) (a := 41) (b := 42) dual_wheel_10476_41 dual_wheel_10517_42
private theorem dual_wheel_10559_21 : block (wheelOk dualG dualD face inc) 10559 21 = true := by decide +kernel
private theorem dual_wheel_10580_21 : block (wheelOk dualG dualD face inc) 10580 21 = true := by decide +kernel
private theorem dual_wheel_10559_42 : block (wheelOk dualG dualD face inc) 10559 42 = true :=
  block_join (lo := 10559) (a := 21) (b := 21) dual_wheel_10559_21 dual_wheel_10580_21
private theorem dual_wheel_10601_21 : block (wheelOk dualG dualD face inc) 10601 21 = true := by decide +kernel
private theorem dual_wheel_10622_21 : block (wheelOk dualG dualD face inc) 10622 21 = true := by decide +kernel
private theorem dual_wheel_10601_42 : block (wheelOk dualG dualD face inc) 10601 42 = true :=
  block_join (lo := 10601) (a := 21) (b := 21) dual_wheel_10601_21 dual_wheel_10622_21
private theorem dual_wheel_10559_84 : block (wheelOk dualG dualD face inc) 10559 84 = true :=
  block_join (lo := 10559) (a := 42) (b := 42) dual_wheel_10559_42 dual_wheel_10601_42
private theorem dual_wheel_10476_167 : block (wheelOk dualG dualD face inc) 10476 167 = true :=
  block_join (lo := 10476) (a := 83) (b := 84) dual_wheel_10476_83 dual_wheel_10559_84
private theorem dual_wheel_10310_333 : block (wheelOk dualG dualD face inc) 10310 333 = true :=
  block_join (lo := 10310) (a := 166) (b := 167) dual_wheel_10310_166 dual_wheel_10476_167
private theorem dual_wheel_9977_666 : block (wheelOk dualG dualD face inc) 9977 666 = true :=
  block_join (lo := 9977) (a := 333) (b := 333) dual_wheel_9977_333 dual_wheel_10310_333
private theorem dual_wheel_9312_1331 : block (wheelOk dualG dualD face inc) 9312 1331 = true :=
  block_join (lo := 9312) (a := 665) (b := 666) dual_wheel_9312_665 dual_wheel_9977_666
private theorem dual_wheel_7982_2661 : block (wheelOk dualG dualD face inc) 7982 2661 = true :=
  block_join (lo := 7982) (a := 1330) (b := 1331) dual_wheel_7982_1330 dual_wheel_9312_1331
private theorem dual_wheel_5321_5322 : block (wheelOk dualG dualD face inc) 5321 5322 = true :=
  block_join (lo := 5321) (a := 2661) (b := 2661) dual_wheel_5321_2661 dual_wheel_7982_2661
private theorem dual_wheel_0_10643 : block (wheelOk dualG dualD face inc) 0 10643 = true :=
  block_join (lo := 0) (a := 5321) (b := 5322) dual_wheel_0_5321 dual_wheel_5321_5322

theorem dual_wheel : ∀ u, (wheelOk dualG dualD face inc) u = true := all_checked dual_wheel_0_10643

end TensorFrontiers.TR10.Cubic.Instance

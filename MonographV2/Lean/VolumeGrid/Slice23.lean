import SevenVolumeLossBridge
import VolumeGrid.Row23
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values23 : Nat→Nat
  | 1=>4136176322547437
  | 2=>4123346973548929
  | 3=>4103255234530850
  | 4=>4074598803095406
  | 5=>4038776798959271
  | 6=>3994085173138992
  | 7=>3941663565986368
  | 8=>3881658559290238
  | 9=>3815842287238945
  | 10=>3743455035727985
  | 11=>3665958473581172
  | 12=>3584398380061371
  | 13=>3498872356973142
  | 14=>3408608850680197
  | 15=>3315231119869518
  | 16=>3217134242121385
  | 17=>3114936702386130
  | 18=>3008272423765518
  | 19=>2897829192879141
  | 20=>2783131467843010
  | 21=>2664432941157700
  | 22=>2541510571880789
  | 23=>2415590609628451
  | 24=>2422963003061678
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_23 : losses 23 = 303299357747822761 :=
  (losses_as_sum24 23).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 23) values23 vol_23_01_exact vol_23_02_exact vol_23_03_exact vol_23_04_exact vol_23_05_exact vol_23_06_exact vol_23_07_exact vol_23_08_exact vol_23_09_exact vol_23_10_exact vol_23_11_exact vol_23_12_exact vol_23_13_exact vol_23_14_exact vol_23_15_exact vol_23_16_exact vol_23_17_exact vol_23_18_exact vol_23_19_exact vol_23_20_exact vol_23_21_exact vol_23_22_exact vol_23_23_exact vol_23_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_23
end ChapterSixVolume

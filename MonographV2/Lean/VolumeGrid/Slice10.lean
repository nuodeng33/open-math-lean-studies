import SevenVolumeLossBridge
import VolumeGrid.Row10
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values10 : Nat→Nat
  | 1=>5643792690499257
  | 2=>5640368118250137
  | 3=>5634854870693824
  | 4=>5626956349377972
  | 5=>5617216695938122
  | 6=>5604963170055371
  | 7=>5590427499288932
  | 8=>5573582306457400
  | 9=>5554096597332333
  | 10=>5532282650610149
  | 11=>5508243251678466
  | 12=>5481303044989338
  | 13=>5452480559713018
  | 14=>5421713343442798
  | 15=>5388926622182026
  | 16=>5354247611541857
  | 17=>5318000226755765
  | 18=>5280421393533244
  | 19=>5241712567796872
  | 20=>5202214447706052
  | 21=>5161378006649080
  | 22=>5120016457898352
  | 23=>5077682235794380
  | 24=>5335181863776404
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_10 : losses 10 = 255329024255815235 :=
  (losses_as_sum24 10).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 10) values10 vol_10_01_exact vol_10_02_exact vol_10_03_exact vol_10_04_exact vol_10_05_exact vol_10_06_exact vol_10_07_exact vol_10_08_exact vol_10_09_exact vol_10_10_exact vol_10_11_exact vol_10_12_exact vol_10_13_exact vol_10_14_exact vol_10_15_exact vol_10_16_exact vol_10_17_exact vol_10_18_exact vol_10_19_exact vol_10_20_exact vol_10_21_exact vol_10_22_exact vol_10_23_exact vol_10_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_10
end ChapterSixVolume

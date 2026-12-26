import SevenVolumeLossBridge
import VolumeGrid.Row18
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values18 : Nat→Nat
  | 1=>4805946196249509
  | 2=>4797909245584213
  | 3=>4784782086248862
  | 4=>4766850274799570
  | 5=>4743166437922886
  | 6=>4714264276389556
  | 7=>4679330618987072
  | 8=>4639134378341271
  | 9=>4593697460822051
  | 10=>4543062862883911
  | 11=>4488264661812480
  | 12=>4428842981354637
  | 13=>4365690390371415
  | 14=>4299381446961900
  | 15=>4229857116574520
  | 16=>4157929250553489
  | 17=>4083045869131434
  | 18=>4005558168091635
  | 19=>3925499631984716
  | 20=>3842285761673450
  | 21=>3756453658872131
  | 22=>3668173187204201
  | 23=>3576257222517334
  | 24=>3689926020284135
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_18 : losses 18 = 282105777632160006 :=
  (losses_as_sum24 18).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 18) values18 vol_18_01_exact vol_18_02_exact vol_18_03_exact vol_18_04_exact vol_18_05_exact vol_18_06_exact vol_18_07_exact vol_18_08_exact vol_18_09_exact vol_18_10_exact vol_18_11_exact vol_18_12_exact vol_18_13_exact vol_18_14_exact vol_18_15_exact vol_18_16_exact vol_18_17_exact vol_18_18_exact vol_18_19_exact vol_18_20_exact vol_18_21_exact vol_18_22_exact vol_18_23_exact vol_18_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_18
end ChapterSixVolume

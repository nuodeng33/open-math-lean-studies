import SevenVolumeLossBridge
import VolumeGrid.Row09
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values09 : Nat→Nat
  | 1=>5734152427744752
  | 2=>5731148020539433
  | 3=>5726330326110261
  | 4=>5719766241589190
  | 5=>5710819039972498
  | 6=>5700209321369025
  | 7=>5687731330054933
  | 8=>5673028326837756
  | 9=>5656238538227790
  | 10=>5637110399364383
  | 11=>5615946591795371
  | 12=>5592923093002345
  | 13=>5567744428566630
  | 14=>5540630201876064
  | 15=>5511778295884532
  | 16=>5481548162919904
  | 17=>5449446335368463
  | 18=>5416355079100739
  | 19=>5382201418917144
  | 20=>5346898358146347
  | 21=>5311064991326491
  | 22=>5274363007747226
  | 23=>5236863010997648
  | 24=>5509436896768092
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_09 : losses 9 = 252477352993549367 :=
  (losses_as_sum24 9).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 9) values09 vol_09_01_exact vol_09_02_exact vol_09_03_exact vol_09_04_exact vol_09_05_exact vol_09_06_exact vol_09_07_exact vol_09_08_exact vol_09_09_exact vol_09_10_exact vol_09_11_exact vol_09_12_exact vol_09_13_exact vol_09_14_exact vol_09_15_exact vol_09_16_exact vol_09_17_exact vol_09_18_exact vol_09_19_exact vol_09_20_exact vol_09_21_exact vol_09_22_exact vol_09_23_exact vol_09_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_09
end ChapterSixVolume

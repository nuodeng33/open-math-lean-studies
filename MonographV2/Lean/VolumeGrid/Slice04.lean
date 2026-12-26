import SevenVolumeLossBridge
import VolumeGrid.Row04
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values04 : Nat→Nat
  | 1=>6149566628278024
  | 2=>6148419330457208
  | 3=>6146580128601159
  | 4=>6143956890987748
  | 5=>6140662130754369
  | 6=>6136651757821541
  | 7=>6131837929973824
  | 8=>6126353067764678
  | 9=>6120075272143431
  | 10=>6112805029213429
  | 11=>6105019133370019
  | 12=>6096477376128171
  | 13=>6087008956196636
  | 14=>6076850635497270
  | 15=>6065927534027577
  | 16=>6054234224374482
  | 17=>6041802772856748
  | 18=>6028695841477769
  | 19=>6015005296270507
  | 20=>6000778163206409
  | 21=>5985772102016291
  | 22=>5970559643715739
  | 23=>5955007301616020
  | 24=>6293534995322580
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_04 : losses 4 = 239557504695704755 :=
  (losses_as_sum24 4).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 4) values04 vol_04_01_exact vol_04_02_exact vol_04_03_exact vol_04_04_exact vol_04_05_exact vol_04_06_exact vol_04_07_exact vol_04_08_exact vol_04_09_exact vol_04_10_exact vol_04_11_exact vol_04_12_exact vol_04_13_exact vol_04_14_exact vol_04_15_exact vol_04_16_exact vol_04_17_exact vol_04_18_exact vol_04_19_exact vol_04_20_exact vol_04_21_exact vol_04_22_exact vol_04_23_exact vol_04_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_04
end ChapterSixVolume

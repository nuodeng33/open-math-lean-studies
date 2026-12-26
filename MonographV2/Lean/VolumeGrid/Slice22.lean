import SevenVolumeLossBridge
import VolumeGrid.Row22
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values22 : Nat→Nat
  | 1=>4282432148619741
  | 2=>4270951483531047
  | 3=>4252318574009242
  | 4=>4226309023369357
  | 5=>4192993716968637
  | 6=>4151704920549967
  | 7=>4103108032380050
  | 8=>4048144578552435
  | 9=>3986075337364990
  | 10=>3917987180398903
  | 11=>3845093759870239
  | 12=>3767862366058490
  | 13=>3686292105170957
  | 14=>3601068901671024
  | 15=>3512259832809819
  | 16=>3419372325911211
  | 17=>3322984453118247
  | 18=>3222740928340121
  | 19=>3117974804994980
  | 20=>3009449661256943
  | 21=>2897363146832145
  | 22=>2781117061663269
  | 23=>2661111035142382
  | 24=>2689787276141053
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_22 : losses 22 = 298724584183051135 :=
  (losses_as_sum24 22).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 22) values22 vol_22_01_exact vol_22_02_exact vol_22_03_exact vol_22_04_exact vol_22_05_exact vol_22_06_exact vol_22_07_exact vol_22_08_exact vol_22_09_exact vol_22_10_exact vol_22_11_exact vol_22_12_exact vol_22_13_exact vol_22_14_exact vol_22_15_exact vol_22_16_exact vol_22_17_exact vol_22_18_exact vol_22_19_exact vol_22_20_exact vol_22_21_exact vol_22_22_exact vol_22_23_exact vol_22_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_22
end ChapterSixVolume

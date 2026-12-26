import SevenVolumeLossBridge
import VolumeGrid.Row05
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values05 : Nat→Nat
  | 1=>6070959976355481
  | 2=>6069392603668996
  | 3=>6067070150438917
  | 4=>6063693275632637
  | 5=>6059474412398400
  | 6=>6054228459916421
  | 7=>6048105261379344
  | 8=>6040800890278972
  | 9=>6032619102371767
  | 10=>6023503571971582
  | 11=>6013416535655639
  | 12=>6002317439192956
  | 13=>5990082577055525
  | 14=>5976961658178867
  | 15=>5962783658266359
  | 16=>5947692468424863
  | 17=>5931460734385948
  | 18=>5914675846813961
  | 19=>5897014570181452
  | 20=>5878845519836692
  | 21=>5860110674401916
  | 22=>5840883754952392
  | 23=>5821274466268977
  | 24=>6147258870895335
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_05 : losses 5 = 241976460358852985 :=
  (losses_as_sum24 5).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 5) values05 vol_05_01_exact vol_05_02_exact vol_05_03_exact vol_05_04_exact vol_05_05_exact vol_05_06_exact vol_05_07_exact vol_05_08_exact vol_05_09_exact vol_05_10_exact vol_05_11_exact vol_05_12_exact vol_05_13_exact vol_05_14_exact vol_05_15_exact vol_05_16_exact vol_05_17_exact vol_05_18_exact vol_05_19_exact vol_05_20_exact vol_05_21_exact vol_05_22_exact vol_05_23_exact vol_05_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_05
end ChapterSixVolume

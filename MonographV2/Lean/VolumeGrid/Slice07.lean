import SevenVolumeLossBridge
import VolumeGrid.Row07
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values07 : Nat→Nat
  | 1=>5907139738256657
  | 2=>5905038834687885
  | 3=>5901430267346775
  | 4=>5896503247005499
  | 5=>5890259838688613
  | 6=>5882213520972222
  | 7=>5873096095799672
  | 8=>5862373486615335
  | 9=>5850286237516798
  | 10=>5836555530271589
  | 11=>5821372904871382
  | 12=>5804458189854950
  | 13=>5785991392597311
  | 14=>5766256152953559
  | 15=>5745051109117055
  | 16=>5722672882057826
  | 17=>5699153570244351
  | 18=>5674313819918920
  | 19=>5648583021782914
  | 20=>5622221608770762
  | 21=>5595231612826777
  | 22=>5567402616872385
  | 23=>5539077845475808
  | 24=>5839414011926525
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_07 : losses 7 = 247054989301344814 :=
  (losses_as_sum24 7).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 7) values07 vol_07_01_exact vol_07_02_exact vol_07_03_exact vol_07_04_exact vol_07_05_exact vol_07_06_exact vol_07_07_exact vol_07_08_exact vol_07_09_exact vol_07_10_exact vol_07_11_exact vol_07_12_exact vol_07_13_exact vol_07_14_exact vol_07_15_exact vol_07_16_exact vol_07_17_exact vol_07_18_exact vol_07_19_exact vol_07_20_exact vol_07_21_exact vol_07_22_exact vol_07_23_exact vol_07_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_07
end ChapterSixVolume

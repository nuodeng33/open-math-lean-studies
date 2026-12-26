import SevenVolumeLossBridge
import VolumeGrid.Row11
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values11 : Nat→Nat
  | 1=>5550610430398164
  | 2=>5546767081096655
  | 3=>5540751774724919
  | 4=>5531750867394243
  | 5=>5520528762552494
  | 6=>5506585895330096
  | 7=>5490114950168171
  | 8=>5470868064303522
  | 9=>5448765468284444
  | 10=>5423838401001309
  | 11=>5396074098462075
  | 12=>5366044311796091
  | 13=>5333487652476626
  | 14=>5298444303404142
  | 15=>5261388063585583
  | 16=>5222545107533592
  | 17=>5181872351476793
  | 18=>5139808673599915
  | 19=>5096436066302145
  | 20=>5052060736779732
  | 21=>5006617666574863
  | 22=>4960100204632985
  | 23=>4912626659261713
  | 24=>5154798178576061
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_11 : losses 11 = 258278201068060051 :=
  (losses_as_sum24 11).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 11) values11 vol_11_01_exact vol_11_02_exact vol_11_03_exact vol_11_04_exact vol_11_05_exact vol_11_06_exact vol_11_07_exact vol_11_08_exact vol_11_09_exact vol_11_10_exact vol_11_11_exact vol_11_12_exact vol_11_13_exact vol_11_14_exact vol_11_15_exact vol_11_16_exact vol_11_17_exact vol_11_18_exact vol_11_19_exact vol_11_20_exact vol_11_21_exact vol_11_22_exact vol_11_23_exact vol_11_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_11
end ChapterSixVolume

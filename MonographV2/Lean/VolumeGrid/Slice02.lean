import SevenVolumeLossBridge
import VolumeGrid.Row02
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values02 : Nat→Nat
  | 1=>6301054702845233
  | 2=>6300455057491641
  | 3=>6299568325122402
  | 4=>6298345578255791
  | 5=>6296772928368449
  | 6=>6294857674864887
  | 7=>6292621257632088
  | 8=>6290017990417907
  | 9=>6287085386086096
  | 10=>6283797100958748
  | 11=>6280224711532568
  | 12=>6276218497344677
  | 13=>6271873589702348
  | 14=>6267161279255956
  | 15=>6262100881755404
  | 16=>6256686544165017
  | 17=>6250912050601329
  | 18=>6244789575489820
  | 19=>6238109485803384
  | 20=>6231268495724081
  | 21=>6224119638823454
  | 22=>6216727725421398
  | 23=>6209099237505243
  | 24=>6571235973560061
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_02 : losses 2 = 234945983149048402 :=
  (losses_as_sum24 2).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 2) values02 vol_02_01_exact vol_02_02_exact vol_02_03_exact vol_02_04_exact vol_02_05_exact vol_02_06_exact vol_02_07_exact vol_02_08_exact vol_02_09_exact vol_02_10_exact vol_02_11_exact vol_02_12_exact vol_02_13_exact vol_02_14_exact vol_02_15_exact vol_02_16_exact vol_02_17_exact vol_02_18_exact vol_02_19_exact vol_02_20_exact vol_02_21_exact vol_02_22_exact vol_02_23_exact vol_02_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_02
end ChapterSixVolume

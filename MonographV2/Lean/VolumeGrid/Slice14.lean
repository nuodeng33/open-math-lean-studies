import SevenVolumeLossBridge
import VolumeGrid.Row14
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values14 : Nat→Nat
  | 1=>5253233334866803
  | 2=>5247891347877829
  | 3=>5238970249806701
  | 4=>5226711232919690
  | 5=>5210967672191503
  | 6=>5191301096996196
  | 7=>5167877999093473
  | 8=>5140666002864602
  | 9=>5109466649104974
  | 10=>5074646139140927
  | 11=>5036088108353608
  | 12=>4994145106999556
  | 13=>4948991403430820
  | 14=>4901443346806973
  | 15=>4850829078902024
  | 16=>4798423159859301
  | 17=>4743562341020772
  | 18=>4687422806919048
  | 19=>4629180144115038
  | 20=>4569681001782398
  | 21=>4508279149741939
  | 22=>4445439683833353
  | 23=>4380810368715763
  | 24=>4572329928071411
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_14 : losses 14 = 267762729484361682 :=
  (losses_as_sum24 14).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 14) values14 vol_14_01_exact vol_14_02_exact vol_14_03_exact vol_14_04_exact vol_14_05_exact vol_14_06_exact vol_14_07_exact vol_14_08_exact vol_14_09_exact vol_14_10_exact vol_14_11_exact vol_14_12_exact vol_14_13_exact vol_14_14_exact vol_14_15_exact vol_14_16_exact vol_14_17_exact vol_14_18_exact vol_14_19_exact vol_14_20_exact vol_14_21_exact vol_14_22_exact vol_14_23_exact vol_14_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_14
end ChapterSixVolume

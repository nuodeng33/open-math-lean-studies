import SevenVolumeLossBridge
import VolumeGrid.Row06
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values06 : Nat→Nat
  | 1=>5990204867604075
  | 2=>5988335825124906
  | 3=>5985431121058789
  | 4=>5981305726419727
  | 5=>5976097633668412
  | 6=>5969620959007668
  | 7=>5961786562914210
  | 8=>5952945524863442
  | 9=>5942888277596752
  | 10=>5931615093259509
  | 11=>5918983577645679
  | 12=>5905126907038651
  | 13=>5890041423997263
  | 14=>5873341259761807
  | 15=>5855725877268490
  | 16=>5837037142324576
  | 17=>5817363812121893
  | 18=>5796782386561420
  | 19=>5775196616717273
  | 20=>5752746966817524
  | 21=>5729917505059255
  | 22=>5706549837914805
  | 23=>5682752026347239
  | 24=>5996154947910478
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_06 : losses 6 = 244473134958772541 :=
  (losses_as_sum24 6).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 6) values06 vol_06_01_exact vol_06_02_exact vol_06_03_exact vol_06_04_exact vol_06_05_exact vol_06_06_exact vol_06_07_exact vol_06_08_exact vol_06_09_exact vol_06_10_exact vol_06_11_exact vol_06_12_exact vol_06_13_exact vol_06_14_exact vol_06_15_exact vol_06_16_exact vol_06_17_exact vol_06_18_exact vol_06_19_exact vol_06_20_exact vol_06_21_exact vol_06_22_exact vol_06_23_exact vol_06_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_06
end ChapterSixVolume

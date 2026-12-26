import SevenVolumeLossBridge
import VolumeGrid.Row16
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values16 : Nat→Nat
  | 1=>5037621546426222
  | 2=>5031099596218997
  | 3=>5020055776905958
  | 4=>5005227213766827
  | 5=>4985826758520827
  | 6=>4961716342989170
  | 7=>4933014560540431
  | 8=>4899517420471600
  | 9=>4861568717773119
  | 10=>4819206819118154
  | 11=>4772716053461553
  | 12=>4722212757517629
  | 13=>4668126092657062
  | 14=>4611383290390364
  | 15=>4551653505756219
  | 16=>4489417603774729
  | 17=>4424802535049410
  | 18=>4358284393064515
  | 19=>4289432749114351
  | 20=>4218695448096803
  | 21=>4145973819547955
  | 22=>4070226966452096
  | 23=>3992390889710133
  | 24=>4146073726573171
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_16 : losses 16 = 274674842253879089 :=
  (losses_as_sum24 16).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 16) values16 vol_16_01_exact vol_16_02_exact vol_16_03_exact vol_16_04_exact vol_16_05_exact vol_16_06_exact vol_16_07_exact vol_16_08_exact vol_16_09_exact vol_16_10_exact vol_16_11_exact vol_16_12_exact vol_16_13_exact vol_16_14_exact vol_16_15_exact vol_16_16_exact vol_16_17_exact vol_16_18_exact vol_16_19_exact vol_16_20_exact vol_16_21_exact vol_16_22_exact vol_16_23_exact vol_16_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_16
end ChapterSixVolume

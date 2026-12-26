import SevenVolumeLossBridge
import VolumeGrid.Row08
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values08 : Nat→Nat
  | 1=>5821829690576223
  | 2=>5819358436134765
  | 3=>5815165526407399
  | 4=>5809373985589299
  | 5=>5801792128969062
  | 6=>5792600830746261
  | 7=>5781711247740526
  | 8=>5769198521204964
  | 9=>5754788913519540
  | 10=>5738680754695653
  | 11=>5720291908055878
  | 12=>5700489635691881
  | 13=>5678695853231718
  | 14=>5655450211881482
  | 15=>5630480140455857
  | 16=>5604033222560537
  | 17=>5576467514122365
  | 18=>5547608764542655
  | 19=>5517610556650353
  | 20=>5486998483115770
  | 21=>5455477283464145
  | 22=>5423481995200872
  | 23=>5390636560168439
  | 24=>5677386470700652
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_08 : losses 8 = 249721478202350088 :=
  (losses_as_sum24 8).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 8) values08 vol_08_01_exact vol_08_02_exact vol_08_03_exact vol_08_04_exact vol_08_05_exact vol_08_06_exact vol_08_07_exact vol_08_08_exact vol_08_09_exact vol_08_10_exact vol_08_11_exact vol_08_12_exact vol_08_13_exact vol_08_14_exact vol_08_15_exact vol_08_16_exact vol_08_17_exact vol_08_18_exact vol_08_19_exact vol_08_20_exact vol_08_21_exact vol_08_22_exact vol_08_23_exact vol_08_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_08
end ChapterSixVolume

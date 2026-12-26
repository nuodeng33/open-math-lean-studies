import SevenVolumeLossBridge
import VolumeGrid.Row12
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values12 : Nat→Nat
  | 1=>5454659494488842
  | 2=>5450384912355470
  | 3=>5443325385029394
  | 4=>5433280250368294
  | 5=>5420621219565236
  | 6=>5405205730918966
  | 7=>5386282994017964
  | 8=>5364497976780029
  | 9=>5339622506681485
  | 10=>5311310939838742
  | 11=>5280518182884288
  | 12=>5246690342789985
  | 13=>5209758693829636
  | 14=>5170873005240327
  | 15=>5129299339599474
  | 16=>5085867817782552
  | 17=>5040741899818642
  | 18=>4994103877933238
  | 19=>4945962929183213
  | 20=>4896757110376486
  | 21=>4846111935664979
  | 22=>4794785052653447
  | 23=>4741601201236782
  | 24=>4967624842019783
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_12 : losses 12 = 261331199196719130 :=
  (losses_as_sum24 12).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 12) values12 vol_12_01_exact vol_12_02_exact vol_12_03_exact vol_12_04_exact vol_12_05_exact vol_12_06_exact vol_12_07_exact vol_12_08_exact vol_12_09_exact vol_12_10_exact vol_12_11_exact vol_12_12_exact vol_12_13_exact vol_12_14_exact vol_12_15_exact vol_12_16_exact vol_12_17_exact vol_12_18_exact vol_12_19_exact vol_12_20_exact vol_12_21_exact vol_12_22_exact vol_12_23_exact vol_12_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_12
end ChapterSixVolume

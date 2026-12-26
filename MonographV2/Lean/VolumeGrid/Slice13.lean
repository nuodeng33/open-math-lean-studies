import SevenVolumeLossBridge
import VolumeGrid.Row13
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values13 : Nat→Nat
  | 1=>5355604320485212
  | 2=>5350753994517084
  | 3=>5342661910933797
  | 4=>5331756139824110
  | 5=>5317504796396429
  | 6=>5300036314689005
  | 7=>5278961230243905
  | 8=>5254583083256735
  | 9=>5226701279571651
  | 10=>5195170444391926
  | 11=>5160433854797805
  | 12=>5122463520990208
  | 13=>5081929378823202
  | 14=>5038259481065691
  | 15=>4992537329361075
  | 16=>4944571462043345
  | 17=>4894861883263747
  | 18=>4843245673843439
  | 19=>4790334845604423
  | 20=>4736044440340621
  | 21=>4680191030926232
  | 22=>4623033222919964
  | 23=>4564560118834656
  | 24=>4773476449183815
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_13 : losses 13 = 264491410631468307 :=
  (losses_as_sum24 13).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 13) values13 vol_13_01_exact vol_13_02_exact vol_13_03_exact vol_13_04_exact vol_13_05_exact vol_13_06_exact vol_13_07_exact vol_13_08_exact vol_13_09_exact vol_13_10_exact vol_13_11_exact vol_13_12_exact vol_13_13_exact vol_13_14_exact vol_13_15_exact vol_13_16_exact vol_13_17_exact vol_13_18_exact vol_13_19_exact vol_13_20_exact vol_13_21_exact vol_13_22_exact vol_13_23_exact vol_13_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_13
end ChapterSixVolume

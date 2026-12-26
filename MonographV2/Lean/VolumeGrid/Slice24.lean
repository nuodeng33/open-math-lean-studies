import SevenVolumeLossBridge
import VolumeGrid.Row24
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values24 : Nat→Nat
  | 1=>3982491109878951
  | 2=>3968925356885398
  | 3=>3946782446608638
  | 4=>3915938500286960
  | 5=>3876574643166016
  | 6=>3828377886619647
  | 7=>3771869726187124
  | 8=>3708186714987814
  | 9=>3637119924140884
  | 10=>3560944661307148
  | 11=>3479792861064285
  | 12=>3393246127233820
  | 13=>3303318688373955
  | 14=>3209097373407884
  | 15=>3109622351538528
  | 16=>3006633018692669
  | 17=>2898891772374050
  | 18=>2786332306967708
  | 19=>2669511487997867
  | 20=>2548781570416128
  | 21=>2423594437091513
  | 22=>2295027039144324
  | 23=>2162750338594686
  | 24=>2148868076454076
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_24 : losses 24 = 308058408418356311 :=
  (losses_as_sum24 24).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 24) values24 vol_24_01_exact vol_24_02_exact vol_24_03_exact vol_24_04_exact vol_24_05_exact vol_24_06_exact vol_24_07_exact vol_24_08_exact vol_24_09_exact vol_24_10_exact vol_24_11_exact vol_24_12_exact vol_24_13_exact vol_24_14_exact vol_24_15_exact vol_24_16_exact vol_24_17_exact vol_24_18_exact vol_24_19_exact vol_24_20_exact vol_24_21_exact vol_24_22_exact vol_24_23_exact vol_24_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_24
end ChapterSixVolume

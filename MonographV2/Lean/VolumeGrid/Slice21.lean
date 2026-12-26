import SevenVolumeLossBridge
import VolumeGrid.Row21
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values21 : Nat→Nat
  | 1=>4421868084522147
  | 2=>4411076657040005
  | 3=>4394455938714140
  | 4=>4370269758650317
  | 5=>4339585757771095
  | 6=>4301837173596486
  | 7=>4257405958406895
  | 8=>4205616833937977
  | 9=>4147941612120792
  | 10=>4084402562429377
  | 11=>4016025162876525
  | 12=>3943184214946764
  | 13=>3866043075807538
  | 14=>3785624982202007
  | 15=>3701720892669330
  | 16=>3614214059706010
  | 17=>3523191573337168
  | 18=>3428691937616553
  | 19=>3330261165080090
  | 20=>3228105697891089
  | 21=>3122542922306266
  | 22=>3013151864205781
  | 23=>2900034070276528
  | 24=>2950266937372652
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_21 : losses 21 = 294333567944292852 :=
  (losses_as_sum24 21).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 21) values21 vol_21_01_exact vol_21_02_exact vol_21_03_exact vol_21_04_exact vol_21_05_exact vol_21_06_exact vol_21_07_exact vol_21_08_exact vol_21_09_exact vol_21_10_exact vol_21_11_exact vol_21_12_exact vol_21_13_exact vol_21_14_exact vol_21_15_exact vol_21_16_exact vol_21_17_exact vol_21_18_exact vol_21_19_exact vol_21_20_exact vol_21_21_exact vol_21_22_exact vol_21_23_exact vol_21_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_21
end ChapterSixVolume

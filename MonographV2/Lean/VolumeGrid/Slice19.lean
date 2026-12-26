import SevenVolumeLossBridge
import VolumeGrid.Row19
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values19 : Nat→Nat
  | 1=>4683021051403854
  | 2=>4674210520506293
  | 3=>4659964252307016
  | 4=>4640199656602866
  | 5=>4614439257251798
  | 6=>4582449278235252
  | 7=>4544666210791971
  | 8=>4500792727179579
  | 9=>4451410595893146
  | 10=>4396781634030689
  | 11=>4337191957001574
  | 12=>4273238046369968
  | 13=>4205598825372537
  | 14=>4134439092433722
  | 15=>4060262884678906
  | 16=>3983247422654903
  | 17=>3903123961778168
  | 18=>3819906309273737
  | 19=>3733921754179090
  | 20=>3644636477728400
  | 21=>3552078214339099
  | 22=>3456668026596500
  | 23=>3357953847258832
  | 24=>3450719571486988
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_19 : losses 19 = 286030165262421496 :=
  (losses_as_sum24 19).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 19) values19 vol_19_01_exact vol_19_02_exact vol_19_03_exact vol_19_04_exact vol_19_05_exact vol_19_06_exact vol_19_07_exact vol_19_08_exact vol_19_09_exact vol_19_10_exact vol_19_11_exact vol_19_12_exact vol_19_13_exact vol_19_14_exact vol_19_15_exact vol_19_16_exact vol_19_17_exact vol_19_18_exact vol_19_19_exact vol_19_20_exact vol_19_21_exact vol_19_22_exact vol_19_23_exact vol_19_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_19
end ChapterSixVolume

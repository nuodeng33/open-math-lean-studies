import SevenVolumeLossBridge
import VolumeGrid.Row17
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values17 : Nat→Nat
  | 1=>4924148080637913
  | 2=>4916701486377440
  | 3=>4904800758806350
  | 4=>4888413188824258
  | 5=>4866963732231946
  | 6=>4840424365970190
  | 7=>4808956779041583
  | 8=>4772202489375981
  | 9=>4730549537606607
  | 10=>4684215167093362
  | 11=>4633205352241677
  | 12=>4578422508422677
  | 13=>4520010014662102
  | 14=>4458416635885544
  | 15=>4393746733776544
  | 16=>4326571011541265
  | 17=>4257072409187543
  | 18=>4184970150279375
  | 19=>4110657007849795
  | 20=>4033703106230240
  | 21=>3954472147566503
  | 22=>3872608472545150
  | 23=>3787821671817004
  | 24=>3921890863961547
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_17 : losses 17 = 278320143165843788 :=
  (losses_as_sum24 17).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 17) values17 vol_17_01_exact vol_17_02_exact vol_17_03_exact vol_17_04_exact vol_17_05_exact vol_17_06_exact vol_17_07_exact vol_17_08_exact vol_17_09_exact vol_17_10_exact vol_17_11_exact vol_17_12_exact vol_17_13_exact vol_17_14_exact vol_17_15_exact vol_17_16_exact vol_17_17_exact vol_17_18_exact vol_17_19_exact vol_17_20_exact vol_17_21_exact vol_17_22_exact vol_17_23_exact vol_17_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_17
end ChapterSixVolume

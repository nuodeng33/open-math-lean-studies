import SevenVolumeLossBridge
import VolumeGrid.Row15
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values15 : Nat→Nat
  | 1=>5147318407854810
  | 2=>5141317082794650
  | 3=>5131523866968978
  | 4=>5118022852568732
  | 5=>5100566389014358
  | 6=>5078755596405591
  | 7=>5052753580739097
  | 8=>5022396015956783
  | 9=>4987877348496102
  | 10=>4949419764449152
  | 11=>4906736059711592
  | 12=>4860548809509078
  | 13=>4811146081263729
  | 14=>4758646394779544
  | 15=>4703769932957161
  | 16=>4646485617629233
  | 17=>4587025666954111
  | 18=>4525423184575781
  | 19=>4462243211934986
  | 20=>4397410363317096
  | 21=>4330350911641981
  | 22=>4261172453965275
  | 23=>4190216793572988
  | 24=>4363232290402092
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_15 : losses 15 = 271156728160313484 :=
  (losses_as_sum24 15).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 15) values15 vol_15_01_exact vol_15_02_exact vol_15_03_exact vol_15_04_exact vol_15_05_exact vol_15_06_exact vol_15_07_exact vol_15_08_exact vol_15_09_exact vol_15_10_exact vol_15_11_exact vol_15_12_exact vol_15_13_exact vol_15_14_exact vol_15_15_exact vol_15_16_exact vol_15_17_exact vol_15_18_exact vol_15_19_exact vol_15_20_exact vol_15_21_exact vol_15_22_exact vol_15_23_exact vol_15_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_15
end ChapterSixVolume

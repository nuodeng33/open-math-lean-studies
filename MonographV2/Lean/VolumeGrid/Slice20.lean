import SevenVolumeLossBridge
import VolumeGrid.Row20
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values20 : Nat→Nat
  | 1=>4555140428958795
  | 2=>4545508883519418
  | 3=>4529961858717820
  | 4=>4508329303749767
  | 5=>4480129984332828
  | 6=>4445374045306511
  | 7=>4403984169511583
  | 8=>4356472393871129
  | 9=>4302915929314333
  | 10=>4244057630567081
  | 11=>4180353473649138
  | 12=>4111833129795607
  | 13=>4039412527994422
  | 14=>3963309806559425
  | 15=>3884440668403279
  | 16=>3801916140574160
  | 17=>3716213935003324
  | 18=>3627614361951450
  | 19=>3535457091688840
  | 20=>3439618910898323
  | 21=>3340663961659616
  | 22=>3238357075652693
  | 23=>3132388704583720
  | 24=>3203910285423837
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_20 : losses 20 = 290103722136089285 :=
  (losses_as_sum24 20).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 20) values20 vol_20_01_exact vol_20_02_exact vol_20_03_exact vol_20_04_exact vol_20_05_exact vol_20_06_exact vol_20_07_exact vol_20_08_exact vol_20_09_exact vol_20_10_exact vol_20_11_exact vol_20_12_exact vol_20_13_exact vol_20_14_exact vol_20_15_exact vol_20_16_exact vol_20_17_exact vol_20_18_exact vol_20_19_exact vol_20_20_exact vol_20_21_exact vol_20_22_exact vol_20_23_exact vol_20_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_20
end ChapterSixVolume

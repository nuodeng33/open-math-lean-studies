import SevenVolumeLossBridge
import VolumeGrid.Row01
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values01 : Nat→Nat
  | 1=>6373950127347851
  | 2=>6373708252558306
  | 3=>6373261654417501
  | 4=>6372651480017499
  | 5=>6371882912077259
  | 6=>6370948020804824
  | 7=>6369857263598119
  | 8=>6368623505836684
  | 9=>6367181995119288
  | 10=>6365583761659582
  | 11=>6363822352532483
  | 12=>6361914242846334
  | 13=>6359807707432761
  | 14=>6357538336912922
  | 15=>6355139912785879
  | 16=>6352521122902551
  | 17=>6349736519230569
  | 18=>6346836726131762
  | 19=>6343702463941850
  | 20=>6340416945492548
  | 21=>6337003828333494
  | 22=>6333361382695343
  | 23=>6329599721870934
  | 24=>6703010092851790
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_01 : losses 1 = 232749026508378251 :=
  (losses_as_sum24 1).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 1) values01 vol_01_01_exact vol_01_02_exact vol_01_03_exact vol_01_04_exact vol_01_05_exact vol_01_06_exact vol_01_07_exact vol_01_08_exact vol_01_09_exact vol_01_10_exact vol_01_11_exact vol_01_12_exact vol_01_13_exact vol_01_14_exact vol_01_15_exact vol_01_16_exact vol_01_17_exact vol_01_18_exact vol_01_19_exact vol_01_20_exact vol_01_21_exact vol_01_22_exact vol_01_23_exact vol_01_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_01
end ChapterSixVolume

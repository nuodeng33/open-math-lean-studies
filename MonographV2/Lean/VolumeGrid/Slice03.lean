import SevenVolumeLossBridge
import VolumeGrid.Row03
namespace ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
def values03 : Nat→Nat
  | 1=>6226238137280670
  | 2=>6225391836657202
  | 3=>6223988001646891
  | 4=>6222101131484829
  | 5=>6219685967553455
  | 6=>6216762573160873
  | 7=>6213302389871414
  | 8=>6209308019969571
  | 9=>6204793551925755
  | 10=>6199699147776801
  | 11=>6193981419203802
  | 12=>6187792323579024
  | 13=>6180773546712991
  | 14=>6173438527623491
  | 15=>6165556114139976
  | 16=>6157089535167527
  | 17=>6148068575771703
  | 18=>6138533770014263
  | 19=>6128562060448497
  | 20=>6118070157587336
  | 21=>6107181725653648
  | 22=>6095925121197536
  | 23=>6084380379274165
  | 24=>6434843491728662
  | _=>0
attribute [local irreducible] losses contribution
theorem loss_exact_03 : losses 3 = 237215619332346302 :=
  (losses_as_sum24 3).trans
  ((congrArg (fun z=>812*24*288*U-z)
     (sum24_congr (contribution 3) values03 vol_03_01_exact vol_03_02_exact vol_03_03_exact vol_03_04_exact vol_03_05_exact vol_03_06_exact vol_03_07_exact vol_03_08_exact vol_03_09_exact vol_03_10_exact vol_03_11_exact vol_03_12_exact vol_03_13_exact vol_03_14_exact vol_03_15_exact vol_03_16_exact vol_03_17_exact vol_03_18_exact vol_03_19_exact vol_03_20_exact vol_03_21_exact vol_03_22_exact vol_03_23_exact vol_03_24_exact)).trans
    (by decide +kernel))
#print axioms loss_exact_03
end ChapterSixVolume

import Mathlib.Data.Rat.BigOperators
import Ch10Closure.ODRow00
import Ch10Closure.ODRow01
import Ch10Closure.ODRow02
import Ch10Closure.ODRow03
import Ch10Closure.ODRow04
import Ch10Closure.ODRow05
import Ch10Closure.ODRow06
import Ch10Closure.ODRow07
import Ch10Closure.ODRow08
import Ch10Closure.ODRow09
import Ch10Closure.ODRow10
import Ch10Closure.ODRow11
import Ch10Closure.ODRow12
import Ch10Closure.ODRow13
import Ch10Closure.ODRow14
import Ch10Closure.ODRow15
import Ch10Closure.ODRow16
import Ch10Closure.ODRow17
import Ch10Closure.ODRow18
import Ch10Closure.ODRow19
import Ch10Closure.ODRow20
import Ch10Closure.ODRow21
import Ch10Closure.ODRow22
import Ch10Closure.ODRow23
import Ch10Closure.ODRow24
import Ch10Closure.ODRow25
import Ch10Closure.ODRow26
import Ch10Closure.ODRow27
import Ch10Closure.ODRow28
import Ch10Closure.ODRow29
import Ch10Closure.ODRow30
import Ch10Closure.ODRow31
import Ch10Closure.ODRow32
import Ch10Closure.ODRow33
import Ch10Closure.ODRow34
import Ch10Closure.ODRow35
import Ch10Closure.ODRow36
import Ch10Closure.ODRow37
import Ch10Closure.ODRow38
import Ch10Closure.ODRow39
import Ch10Closure.ODRow40
import Ch10Closure.ODRow41
import Ch10Closure.ODRow42

namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def BQ (i:Fin 43) : List ℚ := match i.val with
  | 0=>brow00
  | 1=>brow01
  | 2=>brow02
  | 3=>brow03
  | 4=>brow04
  | 5=>brow05
  | 6=>brow06
  | 7=>brow07
  | 8=>brow08
  | 9=>brow09
  | 10=>brow10
  | 11=>brow11
  | 12=>brow12
  | 13=>brow13
  | 14=>brow14
  | 15=>brow15
  | 16=>brow16
  | 17=>brow17
  | 18=>brow18
  | 19=>brow19
  | 20=>brow20
  | 21=>brow21
  | 22=>brow22
  | 23=>brow23
  | 24=>brow24
  | 25=>brow25
  | 26=>brow26
  | 27=>brow27
  | 28=>brow28
  | 29=>brow29
  | 30=>brow30
  | 31=>brow31
  | 32=>brow32
  | 33=>brow33
  | 34=>brow34
  | 35=>brow35
  | 36=>brow36
  | 37=>brow37
  | 38=>brow38
  | 39=>brow39
  | 40=>brow40
  | 41=>brow41
  | 42=>brow42
  | _=>[]
 theorem residual_lit (i:Fin 43) : |∑ j:Fin 43, ((BQ i).getD j.val 0)*(litY.getD j.val 0)| < (1:ℚ)/2^180 := by
  fin_cases i
  · exact row00_ok
  · exact row01_ok
  · exact row02_ok
  · exact row03_ok
  · exact row04_ok
  · exact row05_ok
  · exact row06_ok
  · exact row07_ok
  · exact row08_ok
  · exact row09_ok
  · exact row10_ok
  · exact row11_ok
  · exact row12_ok
  · exact row13_ok
  · exact row14_ok
  · exact row15_ok
  · exact row16_ok
  · exact row17_ok
  · exact row18_ok
  · exact row19_ok
  · exact row20_ok
  · exact row21_ok
  · exact row22_ok
  · exact row23_ok
  · exact row24_ok
  · exact row25_ok
  · exact row26_ok
  · exact row27_ok
  · exact row28_ok
  · exact row29_ok
  · exact row30_ok
  · exact row31_ok
  · exact row32_ok
  · exact row33_ok
  · exact row34_ok
  · exact row35_ok
  · exact row36_ok
  · exact row37_ok
  · exact row38_ok
  · exact row39_ok
  · exact row40_ok
  · exact row41_ok
  · exact row42_ok
 theorem original_residual_rat (i:Fin 43) : |∑ j:Fin 43, ((BQ i).getD j.val 0)*(toPoly (odY center (1/2))).coeff j.val| < (1:ℚ)/2^180 := by
  simp only [toPoly_listCoeff,Y_eq,listCoeff]
  exact residual_lit i
#print axioms original_residual_rat
 theorem original_residual_real (i:Fin 43) : |∑ j:Fin 43, (((BQ i).getD j.val 0:ℚ):ℝ)*((toPoly (odY center (1/2))).map (Rat.castHom ℝ)).coeff j.val| < (1:ℝ)/2^180 := by
  have h:=original_residual_rat i
  have hc (q : ℚ) : (Rat.castHom ℝ) q = (q:ℝ) := rfl
  simp only [Polynomial.coeff_map,hc]
  have e := (Rat.cast_lt (K:=ℝ)).mpr h
  simp only [Rat.cast_abs,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at e
  exact e
#print axioms original_residual_real
end Ch10Closure.OneDirection

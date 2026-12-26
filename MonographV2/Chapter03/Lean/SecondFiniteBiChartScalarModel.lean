import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Rat.Cast.CharZero

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [CommRing E] [Algebra ℚ E]
set_option maxHeartbeats 1000000
def biScalarLabels (x:ℕ→E):Fin 31→E:=![(algebraMap ℚ E (1/1)*((x 41))),(algebraMap ℚ E (1/1)*((x 21))),(algebraMap ℚ E (1/1)*((x 22))),(algebraMap ℚ E (1/1)*((x 23))),(algebraMap ℚ E (1/1)*((x 42))),(algebraMap ℚ E (1/1)*((x 25))),(algebraMap ℚ E (1/1)*((x 26))),(algebraMap ℚ E (1/1)*((x 27))),(algebraMap ℚ E (1/1)*((x 28))),(algebraMap ℚ E (1/1)*((x 29))),(algebraMap ℚ E (1/1)*((x 30))),(algebraMap ℚ E (1/1)*((x 31))),(algebraMap ℚ E (1/1)*((x 32))),(algebraMap ℚ E (1/1)*((x 33))),(algebraMap ℚ E (1/1)*((x 34))),(algebraMap ℚ E (1/1)*((x 35))),(algebraMap ℚ E (1/1)*((x 36))),(algebraMap ℚ E (1/1)*((x 37))),(algebraMap ℚ E (1/1)*((x 38))),(algebraMap ℚ E (1/1)*((x 39))),(algebraMap ℚ E (1/1)*((x 40))),(algebraMap ℚ E (1/1)*((x 19))),(algebraMap ℚ E (1/1)*((x 18))),(algebraMap ℚ E (1/1)*((x 16))),(algebraMap ℚ E (1/1)*((x 17))),(algebraMap ℚ E (1/1)*((x 14))),(algebraMap ℚ E (1/1)*((x 15))),(algebraMap ℚ E (7/8)*((x 10)*(x 11))) + (algebraMap ℚ E (1/1)*((x 12))),(algebraMap ℚ E (1/1)*((x 13))),(algebraMap ℚ E (1/1)*((x 11))),(algebraMap ℚ E (1/1)*((x 10)))]
def biScalarFields (x:ℕ→E):Fin 10→E:=![(algebraMap ℚ E (1/1)*((x 0))) + (algebraMap ℚ E (3/8)*((x 10))),(algebraMap ℚ E (1/1)*((x 1))) + (algebraMap ℚ E (3/8)*((x 11))),(algebraMap ℚ E (1/1)*((x 24))),(algebraMap ℚ E (1/1)*((x 2))),(algebraMap ℚ E (1/1)*((x 3))),(algebraMap ℚ E (1/1)*((x 5))),(algebraMap ℚ E (1/1)*((x 7))),(algebraMap ℚ E (1/1)*((x 8))),(algebraMap ℚ E (1/1)*((x 9))),(algebraMap ℚ E (1/3)*((x 20)))]
def biChartAssignment (y:Fin 31→E) (u:Fin 10→E) (xp up:E):ℕ→E
  | 0=>u 0-algebraMap ℚ E (3/8)*y 30
  | 1=>u 1-algebraMap ℚ E (3/8)*y 29
  | 2=>u 3
  | 3=>u 4
  | 4=>xp
  | 5=>u 5
  | 6=>up
  | 7=>u 6
  | 8=>u 7
  | 9=>u 8
  | 10=>y 30
  | 11=>y 29
  | 12=>y 27-algebraMap ℚ E (7/8)*y 30*y 29
  | 13=>y 28
  | 14=>y 25
  | 15=>y 26
  | 16=>y 23
  | 17=>y 24
  | 18=>y 22
  | 19=>y 21
  | 20=>3*u 9
  | 21=>y 1
  | 22=>y 2
  | 23=>y 3
  | 24=>u 2
  | 25=>y 5
  | 26=>y 6
  | 27=>y 7
  | 28=>y 8
  | 29=>y 9
  | 30=>y 10
  | 31=>y 11
  | 32=>y 12
  | 33=>y 13
  | 34=>y 14
  | 35=>y 15
  | 36=>y 16
  | 37=>y 17
  | 38=>y 18
  | 39=>y 19
  | 40=>y 20
  | 41=>y 0
  | 42=>y 4
  | _=>0
theorem biChartAssignment_labels (y:Fin 31→E) (u:Fin 10→E) (xp up:E):biScalarLabels (biChartAssignment y u xp up)=y:=by
  funext j
  fin_cases j <;> simp [biScalarLabels,biChartAssignment]
  ring
theorem biChartAssignment_fields (y:Fin 31→E) (u:Fin 10→E) (xp up:E):biScalarFields (biChartAssignment y u xp up)=u:=by
  have h3:algebraMap ℚ E (1/3)*3=1:=by
    rw [←map_ofNat (algebraMap ℚ E) 3,←map_mul];norm_num
  funext j
  fin_cases j <;> simp [biScalarFields,biChartAssignment]
  calc
    _=(algebraMap ℚ E (1/3)*3)*u 9:=by ring
    _=_:=by rw [h3,one_mul]
#print axioms biChartAssignment_labels
#print axioms biChartAssignment_fields
end
end MultiplicationBudget.BReflection.Semilinear

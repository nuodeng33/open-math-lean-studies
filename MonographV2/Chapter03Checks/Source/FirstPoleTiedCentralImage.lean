import FirstPoleTiedCentralLast

/-! Compensation in the final three rows. A single term in the third coefficient needs the displacement relation. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 40000000

open Sparse

variable {K : Type} [CommRing K]

theorem eval_negScale (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(0,-162)]=(-162) := by
  change ((-162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_negScale

theorem eval_correctionFactor (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1,787320)]=787320*w 0 := by
  change ((787320:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_correctionFactor

def constant6 : List (IP × IP) :=
  [(outA6,[(0,1)]),(trim.result I8,[(0,-162)]),
   (trim.result I5,trim.result B8),(trim.result I6,trim.result D8)]
def coeffX6 : List (IP × IP) :=
  [(outB6,[(0,1)]),(trim.result X8,[(0,-162)])]
def coeffU6 : List (IP × IP) :=
  [(outC6,[(0,1)]),(trim.result M8,[(0,-162)])]

theorem checkedOutput6 :
    check constant6=true ∧ check coeffX6=true ∧ check coeffU6=true := by
  decide +kernel

theorem matchRow6 (z : State K) (β ℓ : K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA6+β*z.ev outB6+ℓ*z.ev outC6=
      162*(z.ev I8+β*z.ev X8+ℓ*z.ev M8)-z.ev I5*z.ev B8-z.ev I6*z.ev D8 := by
  have a := check_sound (vec z.H z.S z.w) _ checkedOutput6.1
  have b := check_sound (vec z.H z.S z.w) _ checkedOutput6.2.1
  have c := check_sound (vec z.H z.S z.w) _ checkedOutput6.2.2
  simp only [constant6,value,Fix.result_value h,eval_unit,eval_negScale] at a
  simp only [coeffX6,value,Fix.result_value h,eval_unit,eval_negScale] at b
  simp only [coeffU6,value,Fix.result_value h,eval_unit,eval_negScale] at c
  unfold State.ev
  linear_combination a+β*b+ℓ*c

def constant7 : List (IP × IP) :=
  [(outA7,[(0,1)]),(trim.result I9,[(0,-162)]),
   (trim.result I5,trim.result B9),(trim.result I6,trim.result D9)]
def coeffX7 : List (IP × IP) :=
  [(outB7,[(0,1)]),(trim.result X9,[(0,-162)])]
def coeffU7 : List (IP × IP) :=
  [(outC7,[(0,1)]),(trim.result M9,[(0,-162)])]

theorem checkedOutput7 :
    check constant7=true ∧ check coeffX7=true ∧ check coeffU7=true := by
  decide +kernel

theorem matchRow7 (z : State K) (β ℓ : K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA7+β*z.ev outB7+ℓ*z.ev outC7=
      162*(z.ev I9+β*z.ev X9+ℓ*z.ev M9)-z.ev I5*z.ev B9-z.ev I6*z.ev D9 := by
  have a := check_sound (vec z.H z.S z.w) _ checkedOutput7.1
  have b := check_sound (vec z.H z.S z.w) _ checkedOutput7.2.1
  have c := check_sound (vec z.H z.S z.w) _ checkedOutput7.2.2
  simp only [constant7,value,Fix.result_value h,eval_unit,eval_negScale] at a
  simp only [coeffX7,value,Fix.result_value h,eval_unit,eval_negScale] at b
  simp only [coeffU7,value,Fix.result_value h,eval_unit,eval_negScale] at c
  unfold State.ev
  linear_combination a+β*b+ℓ*c

def constant8 : List (IP × IP) :=
  [(outA8,[(0,1)]),(trim.result I10,[(0,-162)]),
   (trim.result I5,trim.result B10),(trim.result I6,trim.result D10)]
def coeffX8 : List (IP × IP) :=
  [(outB8,[(0,1)]),(trim.result X10,[(0,-162)]),
   ([(1,787320)],[(68719476736,2),(4398046511104,-1)])]
def coeffU8 : List (IP × IP) :=
  [(outC8,[(0,1)]),(trim.result M10,[(0,-162)])]

theorem checkedOutput8 :
    check constant8=true ∧ check coeffX8=true ∧ check coeffU8=true := by
  decide +kernel

theorem matchRow8 (z : State K) (β ℓ : K) (h : trim.valid (vec z.H z.S z.w))
    (u : z.w 7=2*z.w 6) :
    z.ev outA8+β*z.ev outB8+ℓ*z.ev outC8=
      162*(z.ev I10+β*z.ev X10+ℓ*z.ev M10)-z.ev I5*z.ev B10-z.ev I6*z.ev D10 := by
  have a := check_sound (vec z.H z.S z.w) _ checkedOutput8.1
  have b := check_sound (vec z.H z.S z.w) _ checkedOutput8.2.1
  have c := check_sound (vec z.H z.S z.w) _ checkedOutput8.2.2
  simp only [constant8,value,Fix.result_value h,eval_unit,eval_negScale] at a
  simp only [coeffX8,value,Fix.result_value h,eval_unit,eval_negScale,eval_correctionFactor,eval_du,u] at b
  simp only [coeffU8,value,Fix.result_value h,eval_unit,eval_negScale] at c
  unfold State.ev
  linear_combination a+β*b+ℓ*c

#print axioms checkedOutput6
#print axioms matchRow6
#print axioms checkedOutput7
#print axioms matchRow7
#print axioms checkedOutput8
#print axioms matchRow8
end
end MultiplicationBudget.BReflection.Balanced.Compensated

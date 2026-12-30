import KSFinalFramePair

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def negFirst : Fin 3 → Fin 8 := ![0,4,6]
def negLast : Fin 3 → Fin 8 := ![3,5,7]
def partner (a : ℚ) : ℚ × ℚ :=
  if a^2 = (5/3:ℚ)^2 then (5/4,3/4) else (5/3,4/3)

theorem partner_eq (a : ℚ) :
    (partner a).1*(partner a).1 - (partner a).2*(partner a).2=1 ∧
    (partner a).2≠0 ∧ a^2≠(partner a).1^2 := by
  rw [partner]
  split
  · rename_i h
    rw [h]
    norm_num
  · rename_i h
    norm_num at h ⊢
    exact h

def weight3 (d : ℚ) (i : Fin 3) := if i=0 then d else 1

def blend (i j : Fin 8) (a b : ℚ) : Fin 8 → ℚ :=
  a • axis ℚ i + b • axis ℚ j

def testX (d : ℚ) (i : Fin 3) :=
  let h := hyperbola (weight3 d i)
  blend 1 (negFirst i) h.1 h.2

def testY (d : ℚ) (i : Fin 3) :=
  let h := partner (hyperbola (weight3 d i)).1
  blend 2 (negLast i) h.1 h.2

def fourX (d : ℚ) : Fin 4 → Fin 8 → ℚ := Fin.cons (axis ℚ 1) (testX d)
def fourY (d : ℚ) : Fin 4 → Fin 8 → ℚ := Fin.cons (axis ℚ 2) (testY d)

theorem blend_norm (d : ℚ) (i : Fin 3) (a b c e : ℚ)
    (ha : a*a - weight3 d i*b*b=1) (hc : c*c-e*e=1) :
    let X := blend 1 (negFirst i) a b
    let Y := blend 2 (negLast i) c e
    vDot ℚ d X X=1 ∧ vDot ℚ d Y Y=1 ∧ vDot ℚ d X Y=0 := by
  fin_cases i <;> norm_num [weight3,negFirst,negLast,blend,axis,Pi.single_apply,vDot] at ha ⊢ <;>
    constructor <;> first | linear_combination ha | linear_combination hc

theorem four_normal (d : ℚ) (i : Fin 4) :
    vDot ℚ d (fourX d i) (fourX d i)=1 ∧
    vDot ℚ d (fourY d i) (fourY d i)=1 ∧ vDot ℚ d (fourX d i) (fourY d i)=0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [fourX,fourY,axis,Pi.single_apply,vDot]
  · simp only [fourX,fourY,Fin.cons_succ]
    exact blend_norm d j _ _ _ _ (hyperbola_eq _).1 (partner_eq _).1

end Actual

end
end KSFinal

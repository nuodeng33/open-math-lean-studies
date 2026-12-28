module

public import WeakColumnBase
public import SevenMarkRationalCertificate

@[expose] public section

namespace Chapter10.WeakJacobian.Paper
open Chapter10.SevenMarkRationalCertificate
abbrev E := Expr 45
def ve (i : Fin 45) : E := .v i
def ce (q : ℚ) : E := .c q
def esub (a b : E) := a.add b.neg
def emul (a b : E) := a.mul b
def term (t : ℚ) (i j : Fin 45) := (ve i).add ((ce t).mul (ve j))
def ut : E := esub (ve 2) ((ce 2).mul (ve 0))
def vt : E := esub (ve 3) ((ce 2).mul (ve 1))
def crossArm (t : ℚ) : E := (ve 8).add (ce t)
def lowerArm (t : ℚ) : E := term t 9 12
def sqArm (t : ℚ) : E := term t 10 13
def linArm (t : ℚ) : E := term t 11 14
def aRow (t : ℚ) : E := esub ((ce 2).mul ((crossArm t).mul (sqArm t))) ((ce 4).mul (term t 16 22))
def bRow (t : ℚ) : E := esub ((ce 2).mul ((crossArm t).mul (linArm t))) ((ce 4).mul (term t 17 23))
def cRow (t : ℚ) : E :=
  esub (esub ((ce 2).mul ((lowerArm t).mul (sqArm t))) (ut.mul ((lowerArm t).mul (lowerArm t)))) ((ce 4).mul (term t 18 24))
def dRow (t : ℚ) : E :=
  esub (esub ((ce 2).mul ((lowerArm t).mul (linArm t))) (vt.mul ((lowerArm t).mul (lowerArm t)))) ((ce 4).mul (term t 19 25))
def delta (t : ℚ) : E := esub (vt.mul (aRow t)) (ut.mul (bRow t))
def numerator (t : ℚ) : E := esub (vt.mul (cRow t)) (ut.mul (dRow t))
def pVal (t : ℚ) := t*t + 4/5*(t+1)
def aVal (t : ℚ) := t*t + 2*t
def cVal (t : ℚ) := -(55/36)*pVal t
def eVal (t : ℚ) := -(73/36)*pVal t
def discVal (t : ℚ) := 4/3*aVal t*aVal t-pVal t*eVal t
def ratioVal (t : ℚ) := (pVal t*cVal t+discVal t)/(pVal t*aVal t)
def markRat (i : Fin 7) : ℚ :=
  ([-6, -6/5, -1, -2/5, -2/7, 2/5, 2/3] : List ℚ).getD i.val 0
def normalExpr (t : ℚ) : E := esub (numerator t) ((ce (ratioVal t)).mul (delta t))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Direct certificate of all 7×45 normal derivative entries computed
from the original weak quadratic equations at the seven rational positions. -/
theorem allNormalRows (i : Fin 7) (j : Fin 45) :
    (normalExpr (markRat i)).jet baseQ (unitQ j) = entry normalRows i.val j.val := by
  fin_cases i <;> revert j <;> decide +kernel

theorem normalRow_derivative_real (i : Fin 7) (j : Fin 45) :
    HasDerivAt (fun t : ℝ => (normalExpr (markRat i)).eval
      (fun k => (baseQ k : ℝ) + t * (unitQ j k : ℝ)))
      (↑(entry normalRows i.val j.val) : ℝ) 0 := by
  have h := (normalExpr (markRat i)).hasDerivAt_real
    (fun k => (baseQ k : ℝ)) (fun k => (unitQ j k : ℝ))
  rw [Expr.jet_ratCast, allNormalRows] at h
  exact h

#print axioms allNormalRows
#print axioms normalRow_derivative_real
end Chapter10.WeakJacobian.Paper

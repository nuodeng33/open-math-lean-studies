import KSFullDualRow

namespace KSKoszul
open Finset
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def dualD (f g : R × R) (H : Both M) : Both M :=
  ![-rowDualD g (H 0) - parity (f.2 • H 1 - f.1 • H 2),
    -rowDualD g (H 1) - parity (f.1 • H 3),
    -rowDualD g (H 2) - parity (f.2 • H 3), -rowDualD g (H 3)]

def inner (H : Both M) : Both M :=
  ![reverseRow (H 0),-reverseRow (H 1),-reverseRow (H 2),reverseRow (H 3)]

def uninner (H : Both M) : Both M :=
  ![revertRow (H 0),revertRow (-H 1),revertRow (-H 2),revertRow (H 3)]

theorem uninnerInner (H : Both M) : uninner (inner H) = H := by
  funext i
  fin_cases i <;> simp [inner,uninner,reverseBack]

theorem innerUninner (H : Both M) : inner (uninner H) = H := by
  funext i
  fin_cases i <;> simp [inner,uninner,backReverse]

theorem signMinus (u : Box M) : parity (-u) = -parity u := by
  funext i
  fin_cases i <;> simp [parity]

theorem innerD (f g : R × R) (H : Both M) :
    inner (dualD f g H) = homD f g (inner H) := by
  funext i
  fin_cases i <;> simp [inner,dualD,homD,reversedSub,reversedNeg,reversedD,
    reversedParity,reversedScale,Dneg,smul_neg,paritySub,parityAdd,signMinus] <;> abel

def whole (H : Both M) := dualize (inner H)
def unwhole (H : Both M) := uninner (restore H)

theorem unwholeWhole (H : Both M) : unwhole (whole H) = H := by
  rw [unwhole,whole,roundTrip,uninnerInner]

theorem wholeUnwhole (H : Both M) : whole (unwhole H) = H := by
  rw [unwhole,whole,innerUninner,roundOther]

theorem wholeD (f g : R × R) (H : Both M) :
    whole (dualD f g H) = product f g (whole H) := by
  rw [whole,innerD,matching,whole]

def wholeParity (X : Both M) : Both M :=
  ![parity (X 0),-parity (X 1),-parity (X 2),parity (X 3)]

def action (H : Both M) : Both R →ₗ[R] M where
  toFun x := ∑ i, testRow (H i) (x i)
  map_add' := by intros; simp [testPlusArg,sum_add_distrib]
  map_smul' := by intros; simp [testRow,smul_sum,smul_smul]

theorem compositionD (f g : R × R) (H : Both M) (x : Both R) :
    action (dualD f g H) x = -action H (wholeParity (product f g x)) := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,Fin.sum_univ_four,dualD,wholeParity,product]
  simp [testSub,testNeg,testDualD,testParity,testScale,testSubArg,testNegArg,testPlusArg,
    parityAdd,paritySub,parityScale,signMinus]
  abel

def pureOut (t : M) : Both M := fun i j => if i = 0 ∧ j = 0 then t else 0

theorem pureOutLast (t : M) : whole (pureOut t) = bottom (bottom t) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [whole,pureOut,inner,dualize,parity,bottom,reverseRow]

theorem pureOutAct (t : M) (x : Both R) : action (pureOut t) x = x 0 0 • t := by
  simp [action,testRow,pureOut,ite_and]

end KSKoszul

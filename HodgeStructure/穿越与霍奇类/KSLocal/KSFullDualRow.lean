import KSFullLocalEndpoint

namespace KSKoszul
open Finset
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def rowDualD (g : R × R) (u : Box M) :=
  ![g.2 • u 1 - g.1 • u 2,g.1 • u 3,g.2 • u 3,0]

def reverseRow (u : Box M) : Box M := ![u 3,-u 2,u 1,u 0]
def revertRow (v : Box M) : Box M := ![v 3,v 2,-v 1,v 0]

theorem reverseBack (u : Box M) : revertRow (reverseRow u) = u := by
  funext i
  fin_cases i <;> simp [reverseRow,revertRow]

theorem backReverse (v : Box M) : reverseRow (revertRow v) = v := by
  funext i
  fin_cases i <;> simp [reverseRow,revertRow]

theorem reversedD (g : R × R) (u : Box M) :
    reverseRow (rowDualD g u) = -D g (reverseRow u) := by
  funext i
  fin_cases i <;> simp [rowDualD,reverseRow,D]

theorem reversedSub (u v : Box M) :
    reverseRow (u-v) = reverseRow u - reverseRow v := by
  funext i
  fin_cases i <;> simp [reverseRow]
  abel

theorem reversedNeg (u : Box M) : reverseRow (-u) = -reverseRow u := by
  funext i
  fin_cases i <;> simp [reverseRow]

theorem reversedParity (u : Box M) : reverseRow (parity u) = parity (reverseRow u) := by
  funext i
  fin_cases i <;> simp [parity,reverseRow]

theorem reversedScale (a : R) (u : Box M) : reverseRow (a • u) = a • reverseRow u := by
  funext i
  fin_cases i <;> simp [reverseRow]

def testRow (u : Box M) (x : Box R) := ∑ i, x i • u i

theorem testNeg (u : Box M) (x : Box R) : testRow (-u) x = -testRow u x := by
  simp [testRow,sum_neg_distrib]

theorem testNegArg (u : Box M) (x : Box R) : testRow u (-x) = -testRow u x := by
  simp [testRow,sum_neg_distrib]

theorem testSub (u v : Box M) (x : Box R) :
    testRow (u-v) x = testRow u x - testRow v x := by
  simp [testRow,smul_sub,sum_sub_distrib]

theorem testPlusArg (u : Box M) (x y : Box R) :
    testRow u (x+y) = testRow u x + testRow u y := by
  simp [testRow,add_smul,sum_add_distrib]

theorem testSubArg (u : Box M) (x y : Box R) :
    testRow u (x-y) = testRow u x - testRow u y := by
  simp [testRow,sub_smul,sum_sub_distrib]

theorem testScale (a : R) (u : Box M) (x : Box R) :
    testRow (a • u) x = testRow u (a • x) := by
  simp [testRow,smul_smul,mul_comm]

theorem testParity (u : Box M) (x : Box R) : testRow (parity u) x = testRow u (parity x) := by
  simp [testRow,Fin.sum_univ_four,parity]

theorem testDualD (g : R × R) (u : Box M) (x : Box R) :
    testRow (rowDualD g u) x = -testRow u (parity (D g x)) := by
  simp [testRow,Fin.sum_univ_four,rowDualD,parity,D,sub_smul,smul_sub,smul_smul,mul_comm]
  abel

end KSKoszul

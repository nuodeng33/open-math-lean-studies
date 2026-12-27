import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
namespace ChapterSixVolume
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def coneRows : List ℕ := [40,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
def coneWeight (j : ℕ) : ℕ := (if j%2=0 then 22 else 20)-j/2
def coneSum (i hi : ℕ) : ℚ :=
    ((List.range (hi+1)).filter (fun k=>i≤k)).foldl
      (fun x k=> x+(Nat.choose k i:ℚ)/22^(k-i)) 0

/-- Exact rational source bound in adjoint_bounds.py, inherited from
seven_bounds.py. This is a coefficient upper-bound function, not
a claim that the actual coefficient estimate is proved yet. -/
def shiftedBound (j : ℕ) (d a b : ℚ) : ℚ :=
  let i:=j/2
  if j%2=0 then d^(22-i)*(coneSum i 20+(21-i:ℕ)*(Nat.choose 22 i:ℚ)/22^(22-i))
  else d^(20-i)*(a*coneSum i 18+(19-i:ℕ)*(Nat.choose 20 i:ℚ)/22^(20-i))+
    b*(Nat.choose 19 i:ℚ)*(d/22)^(19-i)

theorem actualCentralConstants :
    ∀ i:Fin 36, shiftedBound coneRows[i.val]! (159/100) 2 (23/100) <
       ((1123/100)*(23/100):ℚ)^coneWeight coneRows[i.val]! := by
  decide +kernel

theorem actualOuterConstants :
    ∀ i:Fin 36, (708/1000:ℚ)^coneWeight coneRows[i.val]! *
       shiftedBound coneRows[i.val]! 1 ((708/1000:ℚ)^2)⁻¹ ((1/10)/(708/1000)) <
       ((1123/100)*(1/10):ℚ)^coneWeight coneRows[i.val]! := by
  decide +kernel

theorem additionalConstants :
    (2:ℚ)^2 < (159/100:ℚ)^3 ∧ 2*(708/1000:ℚ)^2>1 ∧
    (1:ℚ)<((1123/100)*(23/100):ℚ)^3 ∧
    (159/100:ℚ)/22<((1123/100)*(23/100):ℚ)^4 ∧
    (708/1000:ℚ)^7<((1123/100)*(1/10):ℚ)^3 ∧
    (708/1000:ℚ)^8/22<((1123/100)*(1/10):ℚ)^4 := by decide +kernel

#print axioms actualCentralConstants
#print axioms actualOuterConstants
#print axioms additionalConstants
end ChapterSixVolume

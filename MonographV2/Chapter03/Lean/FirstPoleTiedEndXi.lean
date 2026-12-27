import FirstPoleTiedQBase
import FirstPoleTiedEndSmall
import FirstPoleTiedEndMove
import FirstPoleTiedPins

/-! Row four forces the product cx to be small even when both c and u have poles. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

open Central IsLocalRing

def rareTerm : Term := decode (281476050452480,-3240)
def ordinaryFour := ((topData4.take 54)++topData4.drop 55).map decode
def muteBoth (i : Fin 11) := decide (i=7 ∨ i=8)
theorem cleanFour : avoids muteBoth ordinaryFour=true := by decide +kernel
theorem vanishingFour : vanishingAtT ordinaryFour=true := by decide +kernel

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem rowFour (w : Fin 11 → K) :
    evalTerms (topData4.map decode) w=evalTerms ordinaryFour w-3240*(w 5*w 8) := by
  have split : topData4.map decode=(topData4.take 54).map decode++
      ([rareTerm]++(topData4.drop 55).map decode) := rfl
  have e : evalTerms [rareTerm] w=(-3240:K)*w 5*w 8 := by
    change termEval w rareTerm+0=_
    rw [termEval_explicit]
    change ((-3240:ℤ):K)*w 0^0*w 1^0*w 2^0*w 3^0*w 4^0*w 5^1*w 6^0*w 7^0*
      w 8^1*w 9^0*w 10^0+0=_
    simp
  rw [split,ordinaryFour,List.map_append,joined,joined,joined,e]
  ring

theorem product_small (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (w : Fin 11 → K) (t : w 6=1)
    (sm : ∀ i,i≠6 → i≠7 → i≠8 → V (w i)<1)
    (eq : evalTerms (topData4.map decode) w=0) : V (w 5*w 8)<1 := by
  let v : Fin 11 → K := fun i => if muteBoth i then 0 else w i
  have h : V (evalTerms ordinaryFour v)<1 := by
    apply at_t_small V _ vanishingFour v t
    intro i hi
    by_cases z : i=7 ∨ i=8
    · simp [v,muteBoth,z]
    simpa [v,muteBoth,z] using sm i hi (fun e => z (.inl e)) (fun e => z (.inr e))
  rw [erase_unused muteBoth _ cleanFour w v (by
    intro i hi
    simp [v,hi])] at h
  rw [rowFour] at eq
  rw [sub_eq_zero.mp eq,map_mul,norm3240,one_mul] at h
  exact h

#print axioms cleanFour
#print axioms vanishingFour
#print axioms rowFour
#print axioms product_small
end
end MultiplicationBudget.BReflection.Balanced.Blowup

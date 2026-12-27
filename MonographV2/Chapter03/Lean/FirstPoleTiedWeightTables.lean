import FirstPoleTiedPins
import FirstPoleTiedWTerms
import BReflection.TransferResidueConsumer

/-! Compare specialized leading rows with the archived ideals or with explicit nonzero constants. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open Ninth (chartVal)

def lastRow : Fin 7 → Fin 11 := ![4,5,6,7,8,9,10]

variable {K : Type} [Field K] [CharP K 31]

omit [CharP K 31] in
theorem prepare {n : ℕ} {w : Fin 11 → K} {p : Fin 7 → List Term} (h : ∀ j,evalTerms (p j) w=0)
    (u : Fin 11 → Option ℤ) (slot : Fin 11 → Fin (n+2)) (x : ℕ → K)
    (e : w=setAt u (chartVal x ∘ slot)) (j : Fin 7) :
    evalTerms ((p j).map (pin u)) (chartVal x ∘ slot)=0 := by
  rw [pin_list,←e,h]

theorem rejectNumber {n : ℕ} (slot : Fin 11 → Fin (n+2)) (p : List Term) (x : ℕ → K)
    (e : evalTerms p (chartVal x ∘ slot)=0) (k : ℕ)
    (d : digitCheck slot p=true) (c : packedRow slot p=[(0,k)]) (hk : ¬31 ∣ k) : False := by
  have t := packedRow_eval slot p x (digitCheck_sound slot p d)
  rw [c,e] at t
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at t
  exact hk ((CharP.cast_eq_zero_iff K 31 k).mp t)

#print axioms prepare
#print axioms rejectNumber
end
end MultiplicationBudget.BReflection.Balanced.Blowup

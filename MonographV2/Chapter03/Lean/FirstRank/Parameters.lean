import FirstRank.ParamBound
import FirstRank.ParamScale

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 230000
set_option maxRecDepth 8000


variable {R : Type} [CommRing R]
variable {E : Type} [Field E] [CharZero E]

omit [CharZero E] in
theorem parameters_scaled (V : ValuationSubring E) (z : Point E) (u : E) (t : V)
    (h : ∀ i, parameters z u i ∈ V) :
    ∀ i, parameters (weighted z (t:E)) (u*(t:E)) i ∈ V := by
  intro i
  fin_cases i
  · change parameters (weighted z (t:E)) (u*(t:E)) 0 ∈ V
    rw [scaled_slot0]
    exact V.toSubring.mul_mem (h 0) (pow_mem t.property 2)
  · change parameters (weighted z (t:E)) (u*(t:E)) 1 ∈ V
    rw [scaled_slot1]
    exact V.toSubring.mul_mem (h 1) (pow_mem t.property 3)
  · change parameters (weighted z (t:E)) (u*(t:E)) 2 ∈ V
    rw [scaled_slot2]
    exact V.toSubring.mul_mem (h 2) (pow_mem t.property 4)
  · change parameters (weighted z (t:E)) (u*(t:E)) 3 ∈ V
    rw [scaled_slot3]
    exact V.toSubring.mul_mem (h 3) (pow_mem t.property 2)
  · change parameters (weighted z (t:E)) (u*(t:E)) 4 ∈ V
    rw [scaled_slot4]
    exact V.toSubring.mul_mem (h 4) (pow_mem t.property 3)
  · change parameters (weighted z (t:E)) (u*(t:E)) 5 ∈ V
    rw [scaled_slot5]
    exact V.toSubring.mul_mem (h 5) (pow_mem t.property 4)
  · change parameters (weighted z (t:E)) (u*(t:E)) 6 ∈ V
    rw [scaled_slot6]
    exact V.toSubring.mul_mem (h 6) (pow_mem t.property 5)
  · change parameters (weighted z (t:E)) (u*(t:E)) 7 ∈ V
    rw [scaled_slot7]
    exact V.toSubring.mul_mem (h 7) (pow_mem t.property 6)
  · change parameters (weighted z (t:E)) (u*(t:E)) 8 ∈ V
    rw [scaled_slot8]
    exact V.toSubring.mul_mem (h 8) (pow_mem t.property 2)
  · change parameters (weighted z (t:E)) (u*(t:E)) 9 ∈ V
    rw [scaled_slot9]
    exact V.toSubring.mul_mem (h 9) (pow_mem t.property 4)
  · change parameters (weighted z (t:E)) (u*(t:E)) 10 ∈ V
    rw [scaled_slot10]
    exact V.toSubring.mul_mem (h 10) (pow_mem t.property 2)
  · change parameters (weighted z (t:E)) (u*(t:E)) 11 ∈ V
    rw [scaled_slot11]
    exact V.toSubring.mul_mem (h 11) (pow_mem t.property 4)
  · change parameters (weighted z (t:E)) (u*(t:E)) 12 ∈ V
    rw [scaled_slot12]
    exact V.toSubring.mul_mem (h 12) (pow_mem t.property 8)
  · exact h 13
  · exact h 14
  · exact h 15

#print axioms parameters_bounded
#print axioms parameters_scaled

end
end MultiplicationBudget.BReflection.FirstRank

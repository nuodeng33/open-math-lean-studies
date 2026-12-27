import SecondPoleLinkShiftForms

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

/-- All coefficients except the final constant labels already belong
to the corresponding omitted-coordinate fields. -/
def dispAway (z : Fin 31→E) (j : Fin 31) (i : Fin 31) : generated (away z j) :=
  if h : i≠j then inside (away z j) ⟨i,h⟩ else 0

theorem dispF_nonzero (z : Fin 31→E) (hz : AlgebraicIndependent ℚ z)
    (ho : Odd (Module.finrank ↥(generated z) E)) (t : E) : dispF z t≠0 := by
  intro h
  apply (Nat.not_even_iff_odd.mpr ho)
  let w := dispAway z 16
  let φ := (generated (away z 16)).val
  refine terminal_quadratic_even hz 16 (-3) (dispF1 w) (dispFConst w) 1
    (by norm_num) one_ne_zero t ?_
  change z 16*φ 1=φ (-3)*t^2+φ (dispF1 w)*t+φ (dispFConst w)
  have h17 : φ (w 17)=z 17 := rfl
  have h20 : φ (w 20)=z 20 := rfl
  have h24 : φ (w 24)=z 24 := rfl
  have h28 : φ (w 28)=z 28 := rfl
  simp only [dispF1,dispFConst,map_one,map_mul,map_neg,map_ofNat,map_add,h17,h20,h24,h28]
  unfold dispF dispF1 dispFConst at h
  linear_combination -h

theorem dispJF_nonzero (z : Fin 31→E) (hz : AlgebraicIndependent ℚ z)
    (ho : Odd (Module.finrank ↥(generated z) E)) (t : E) :
    dispJ z t-5*dispF z t≠0 := by
  intro h
  apply (Nat.not_even_iff_odd.mpr ho)
  let w := dispAway z 13
  let φ := (generated (away z 13)).val
  let B := dispJ1 w-5*dispF1 w
  let C := dispJConst w-5*(dispFConst w-w 16)
  refine terminal_quadratic_even hz 13 24 B C 1 (by norm_num) one_ne_zero t ?_
  change z 13*φ 1=φ 24*t^2+φ B*t+φ C
  have h16 : φ (w 16)=z 16 := rfl
  have h17 : φ (w 17)=z 17 := rfl
  have h20 : φ (w 20)=z 20 := rfl
  have h21 : φ (w 21)=z 21 := rfl
  have h24 : φ (w 24)=z 24 := rfl
  have h25 : φ (w 25)=z 25 := rfl
  have h28 : φ (w 28)=z 28 := rfl
  simp only [B,C,dispJ1,dispJConst,dispF1,dispFConst,shiftMissing,
    map_one,map_mul,map_neg,map_ofNat,map_add,map_sub,map_div₀,
    h16,h17,h20,h21,h24,h25,h28]
  unfold dispJ dispF dispJ1 dispJConst dispF1 dispFConst shiftMissing at h
  linear_combination -h

#print axioms dispAway
#print axioms dispF_nonzero
#print axioms dispJF_nonzero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

import SecondPoleLinkShiftField
import SecondPoleLinkShiftCubic
import SecondPoleLinkShiftPacked

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

/-- The value of the omitted Y17, in units of Y29/24. -/
def shiftMissing (z : Fin 31→E) :=
  -((-16*z 28*z 28*z 28)+ 
    (2/3*z 28*z 28*z 25)+ 
    (32*z 28*z 24)+ 
    (-2/3*z 25*z 24)+ 
    (-1*z 28*z 21)+ 
    (16*z 28*z 28*z 17)+ 
    (-16*z 24*z 17)+ 
    (1*z 21*z 17)+ 
    (-24*z 28*z 17*z 17)+ 
    (-1*z 25*z 17*z 17)+ 
    (40*z 17*z 17*z 17)+ 
    (-16*z 20))

/-- The ten unmarked variable coordinates may be chosen at either
quartic scale. Slot 37 is fixed by the physical cubic. -/
def shiftArgs (z : Fin 31→E) (u : ℕ→E) (i : ℕ) :=
  if h : marked i=true then z (shiftEmbedding ⟨i,h⟩)
  else if i=37 then shiftMissing z else u i

omit [CharZero E] in
theorem shift_args_marked (z : Fin 31→E) (u : ℕ→E) (i : Label) :
    z (shiftEmbedding i)=shiftArgs z u i.val := by
  rw [shiftArgs,dite_eq_left i.property]

theorem shift_args_missing (y : Fin 31→E) (d : E) (hy : y 29≠0)
    (hc : shiftCubic (y 28) (y 24) (y 20) (y 29) (y 25) (y 21) (y 17) d=0) :
    shiftMissing (shiftLabels y d)=y 17/shiftRatio y := by
  let z := shiftLabels y d
  have h₁ : z 28=y 28 := rfl
  have h₂ : z 24=y 24 := rfl
  have h₃ : z 20=y 20 := rfl
  have h₄ : z 25=y 25/shiftRatio y := rfl
  have h₅ : z 21=y 21/shiftRatio y := rfl
  have h₆ : z 17=d := rfl
  change shiftMissing z=_
  rw [shiftMissing,h₁,h₂,h₃,h₄,h₅,h₆]
  apply mul_right_cancel₀ (show shiftRatio y≠0 from div_ne_zero hy (by norm_num))
  unfold shiftCubic at hc
  unfold shiftRatio
  linear_combination (norm := (field_simp; ring)) -hc

theorem shift_args_row2 (z : Fin 31→E) (u : ℕ→E) :
    evalR 41 (shiftArgs z u) rawResidue2=0 := by
  let x := shiftArgs z u
  have h13 : x 13=z 28 := rfl
  have h14 : x 14=z 25 := rfl
  have h17 : x 17=z 24 := rfl
  have h19 : x 19=z 21 := rfl
  have h24 : x 24=z 17 := rfl
  have h37 : x 37=shiftMissing z := rfl
  have h40 : x 40=z 20 := rfl
  change evalR 41 x rawResidue2=0
  rw [shift_eval2,shiftEval2,h13,h14,h17,h19,h24,h37,h40,shiftMissing]
  ring

theorem shift_cubic_labels (y : Fin 31→E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (d : E)
    (hc : shiftCubic (y 28) (y 24) (y 20) (y 29) (y 25) (y 21) (y 17) d=0) :
    AlgebraicIndependent ℚ (shiftLabels y d) ∧
      Odd (Module.finrank ↥(generated (shiftLabels y d)) E) := by
  let z := shiftLabels y d
  let u : ℕ→E := fun _ => 0
  exact shift_replace_labels y hy ho d (shiftArgs z u) (shift_args_marked z u)
    (shift_args_missing y d (hy.ne_zero 29) hc) (shift_args_row2 z u)

theorem shift_tail_impossible (z : Fin 31→E) (hz : AlgebraicIndependent ℚ z)
    (ho : Odd (Module.finrank ↥(generated z) E)) (u : ℕ→E)
    (h : Vanishing (shiftArgs z u) ∨ PoleRows (shiftArgs z u)) : False := by
  rcases h with h|h
  · exact bounded_rows_excluded _ hz shiftEmbedding _ (shift_args_marked z u) ho h
  exact pole_rows_excluded _ hz shiftEmbedding _ (shift_args_marked z u) h

#print axioms shiftMissing
#print axioms shiftArgs
#print axioms shift_args_marked
#print axioms shift_args_missing
#print axioms shift_args_row2
#print axioms shift_cubic_labels
#print axioms shift_tail_impossible
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

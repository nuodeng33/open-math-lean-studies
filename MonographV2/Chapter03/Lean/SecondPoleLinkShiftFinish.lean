import SecondPoleLinkShiftSystem
import SecondPoleLinkShiftForms
import SecondPoleLinkShiftMatch

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

theorem disp_value_head (z : Fin 31→E) (u : ℕ→E) :
    dispValue (shiftArgs z u) biProjectedRow1=dispA1 z*u 0+dispB1 z*u 8 := by
  let x := shiftArgs z u
  have h0 : x 0=u 0 := rfl
  have h8 : x 8=u 8 := rfl
  have h10 : x 10=z 30 := rfl
  have h12 : x 12=z 27 := rfl
  have h13 : x 13=z 28 := rfl
  have h14 : x 14=z 25 := rfl
  have h15 : x 15=z 26 := rfl
  have h16 : x 16=z 23 := rfl
  have h24 : x 24=z 17 := rfl
  change dispValue x _=_
  rw [dispValue,disp_read_1,shift_collect_sound,show shiftCollect dispList1=
    [(-24,[0,13]),(7,[8,10,13]),(-1,[0,14]),(-3/8,[8,10,14]),
     (-8,[8,15]),(1/2,[8,16]),(120,[0,24]),(-1,[8,12,24])] by decide +kernel]
  norm_num [shiftFactorsValue,dispA1,dispB1,h0,h8,h10,h12,h13,h14,h15,h16,h24,map_div₀]
  ring

/-- Reduction to the two scalar equations and the actual eight
intercepts. The missing Y17 row follows from the original cubic. -/
theorem disp_remaining_excluded (z : Fin 31→E) (hz : AlgebraicIndependent ℚ z)
    (ho : Odd (Module.finrank ↥(generated z) E)) (u : ℕ→E)
    (hs : DispSystem (shiftArgs z u)) (hf : u 2=dispF z (u 5))
    (hj : dispValue (shiftArgs z u) biProjectedRow1=dispJ z (u 5)+3*u 2) : False := by
  apply shift_tail_impossible z hz ho u
  left
  apply disp_system_vanishing _ hs (shift_args_row2 z u)
  · rw [shift_args_row8,hf,sub_self]
  rw [shift_args_row10,←disp_value_head, hj,sub_self]

#print axioms disp_value_head
#print axioms disp_remaining_excluded
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

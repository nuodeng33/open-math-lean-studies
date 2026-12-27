import FirstPoleTiedTerminalForm0
import FirstPoleTiedTerminalForm1
import FirstPoleTiedTerminalForm2
import FirstPoleTiedTerminalForm3
import FirstPoleTiedTerminalForm4

/-! Nine equations on the limiting point. Adding the first two removes every term except the scaled product. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 13900000

variable {K : Type} [Field K] [CharP K 31]

structure Nine (w : Fin 11 → K) : Prop where
  e0 : 12*w 0^2 + 25*w 0*w 1 + 14*w 0*w 2 + 22*w 1*w 2 + 4*w 2^2=0
  e1 : 19*w 0^2 + 6*w 0*w 1 + 17*w 0*w 2 + 9*w 1*w 2 + 27*w 2^2 + 22*w 5=0
  e2 : 24*w 0^3*w 8 + 15*w 0^2*w 1*w 8 + 14*w 0*w 1^2*w 8 + 19*w 0^2*w 2*w 8 + 18*w 0*w 1*w 2*w 8 + 24*w 0*w 2^2*w 8 + 29*w 1*w 2^2*w 8 + 9*w 2^3*w 8 + 30*w 3*w 8 + 2*w 9=0
  e3 : 1*w 0^3*w 8 + 26*w 0^2*w 1*w 8 + 9*w 0*w 1^2*w 8 + 19*w 0^2*w 2*w 8 + 21*w 0*w 1*w 2*w 8 + 6*w 0*w 2^2*w 8 + 9*w 2^3*w 8 + 30*w 4*w 8 + 2*w 10=0
  e4 : 24*w 0 + 20*w 1 + 27*w 2=0
  e5 : 24*w 0^3 + 15*w 0^2*w 1 + 14*w 0*w 1^2 + 19*w 0^2*w 2 + 18*w 0*w 1*w 2 + 24*w 0*w 2^2 + 29*w 1*w 2^2 + 9*w 2^3 + 29*w 3 + 23*w 8=0
  e6 : 30*w 0^3 + 27*w 0^2*w 1 + 9*w 0*w 1^2 + 27*w 0^2*w 2 + 7*w 0*w 1*w 2 + 26*w 0*w 2^2 + 9*w 2^3 + 29*w 4 + 23*w 8=0
  e7 : 27*w 0^3 + 16*w 0^2*w 1 + 11*w 0*w 1^2 + 29*w 0^2*w 2 + 15*w 0*w 1*w 2 + 7*w 0*w 2^2 + 6*w 1*w 2^2 + 3*w 2^3 + 16*w 3 + 16*w 4 + 17*w 0*w 5 + 9*w 1*w 5 + 23*w 2*w 5 + 9*w 8=0
  e8 : 30*w 0^3*w 3 + 27*w 0^2*w 1*w 3 + 9*w 0*w 1^2*w 3 + 27*w 0^2*w 2*w 3 + 7*w 0*w 1*w 2*w 3 + 26*w 0*w 2^2*w 3 + 9*w 2^3*w 3 + 7*w 0^3*w 4 + 16*w 0^2*w 1*w 4 + 17*w 0*w 1^2*w 4 + 12*w 0^2*w 2*w 4 + 13*w 0*w 1*w 2*w 4 + 7*w 0*w 2^2*w 4 + 2*w 1*w 2^2*w 4 + 22*w 2^3*w 4=0

theorem nine (w : Fin 11 → K) (e : ∀ i,evalTerms (endInitial i) w=0) : Nine w :=
  ⟨form0 w (e 0),
   form1 w (e 1),
   form2 w (e 2),
   form3 w (e 3),
   form4 w (e 4),
   form5 w (e 5),
   form6 w (e 6),
   form7 w (e 7),
   form8 w (e 8)⟩

theorem Nine.product_zero {w : Fin 11 → K} (s : Nine w) : w 5=0 := by
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  linear_combination 24*s.e0 + 24*s.e1 -
    (24*(w 0^2+w 0*w 1+w 0*w 2+w 1*w 2+w 2^2)+17*w 5)*hp

theorem Nine.pivot {w : Fin 11 → K} (s : Nine w) (h : w 0=1) :
    w 1=5-6*w 2 ∧ (w 2=5 ∨ w 2=4) := by
  have a := s.e0
  have b := s.e4
  rw [h] at a b
  apply Endpoint.endpoint_split
  · linear_combination a
  · linear_combination b

#print axioms nine
#print axioms Nine.product_zero
#print axioms Nine.pivot
end
end MultiplicationBudget.BReflection.Balanced.Blowup

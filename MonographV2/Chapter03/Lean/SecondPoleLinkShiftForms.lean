import SecondPoleLinkShiftArgs

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

def dispA0 (z : Fin 31→E) :=
    (16*z 28*z 28)+
    (-16*z 24)+
    (1*z 21)+
    (-48*z 28*z 17)+
    (-2*z 25*z 17)+
    (120*z 17*z 17)

def dispB0 (z : Fin 31→E) :=
    (-28*z 30*z 28*z 28)+
    (2/3*z 27*z 28*z 28)+
    (4/3*z 30*z 28*z 25)+
    (32*z 28*z 26)+
    (-2/3*z 25*z 26)+
    (-1*z 28*z 23)+
    (12*z 30*z 24)+
    (-2/3*z 27*z 24)+
    (-16*z 22)+
    (-5/8*z 30*z 21)+
    (14*z 30*z 28*z 17)+
    (-3/4*z 30*z 25*z 17)+
    (-16*z 26*z 17)+
    (1*z 23*z 17)+
    (-1*z 27*z 17*z 17)+
    (1*z 19)

def dispF1 (z : Fin 31→E) :=
    (-2*z 28*z 28)+
    (2*z 24)+
    (6*z 28*z 17)+
    (-6*z 17*z 17)

def dispFConst (z : Fin 31→E) :=
    (-2*z 28*z 24*z 17)+
    (3*z 28*z 28*z 17*z 17)+
    (3*z 24*z 17*z 17)+
    (-9*z 28*z 17*z 17*z 17)+
    (7*z 17*z 17*z 17*z 17)+
    (1*z 28*z 20)+
    (-1*z 17*z 20)

def dispA1 (z : Fin 31→E) :=
    (-24*z 28)+
    (-1*z 25)+
    (120*z 17)

def dispB1 (z : Fin 31→E) :=
    (7*z 30*z 28)+
    (-3/8*z 30*z 25)+
    (-8*z 26)+
    (1/2*z 23)+
    (-1*z 27*z 17)

def dispJ1 (z : Fin 31→E) :=
    (-10*z 28*z 28)+
    (10*z 24)+
    (-1*z 21)+
    (30*z 28*z 17)+
    (2*z 25*z 17)+
    (-102*z 17*z 17)

def dispJConst (z : Fin 31→E) :=
    (16*z 28*z 28*z 24)+
    (-2/3*z 28*z 25*z 24)+
    (-16*z 24*z 24)+
    (1*z 24*z 21)+
    (-32*z 28*z 28*z 28*z 17)+
    (4/3*z 28*z 28*z 25*z 17)+
    (38*z 28*z 24*z 17)+
    (-4/3*z 25*z 24*z 17)+
    (-2*z 28*z 21*z 17)+
    (47*z 28*z 28*z 17*z 17)+
    (7*z 24*z 17*z 17)+
    (2*z 21*z 17*z 17)+
    (-93*z 28*z 17*z 17*z 17)+
    (-5/3*z 25*z 17*z 17*z 17)+
    (99*z 17*z 17*z 17*z 17)+
    (11*z 16)+
    (1*z 17*shiftMissing z)+
    (-11*z 28*z 20)+
    (2/3*z 25*z 20)+
    (-21*z 17*z 20)

def dispF (z : Fin 31→E) (t : E) :=
  -3*t^2+dispF1 z*t+dispFConst z-z 16

def dispJ (z : Fin 31→E) (t : E) :=
  9*t^2+dispJ1 z*t+dispJConst z-z 13

theorem shift_args_row0 (z : Fin 31→E) (u : ℕ→E) :
    evalR 41 (shiftArgs z u) rawResidue0=dispA0 z*u 0+dispB0 z*u 8 := by
  let x := shiftArgs z u
  have h0 : x 0=u 0 := rfl
  have h8 : x 8=u 8 := rfl
  have h10 : x 10=z 30 := rfl
  have h12 : x 12=z 27 := rfl
  have h13 : x 13=z 28 := rfl
  have h14 : x 14=z 25 := rfl
  have h15 : x 15=z 26 := rfl
  have h16 : x 16=z 23 := rfl
  have h17 : x 17=z 24 := rfl
  have h18 : x 18=z 22 := rfl
  have h19 : x 19=z 21 := rfl
  have h24 : x 24=z 17 := rfl
  have h39 : x 39=z 19 := rfl
  change evalR 41 x rawResidue0=_
  rw [shift_eval0,shiftEval0,h0,h8,h10,h12,h13,h14,h15,h16,h17,h18,h19,h24,h39,
    dispA0,dispB0]
  ring

theorem shift_args_row8 (z : Fin 31→E) (u : ℕ→E) :
    evalR 41 (shiftArgs z u) rawResidue8=dispF z (u 5)-u 2 := by
  let x := shiftArgs z u
  have h2 : x 2=u 2 := rfl
  have h5 : x 5=u 5 := rfl
  have h13 : x 13=z 28 := rfl
  have h17 : x 17=z 24 := rfl
  have h24 : x 24=z 17 := rfl
  have h36 : x 36=z 16 := rfl
  have h40 : x 40=z 20 := rfl
  change evalR 41 x rawResidue8=_
  rw [shift_eval8,shiftEval8,h2,h5,h13,h17,h24,h36,h40,
    dispF,dispF1,dispFConst]
  ring

theorem shift_args_row10 (z : Fin 31→E) (u : ℕ→E) :
    evalR 41 (shiftArgs z u) rawResidue10=dispJ z (u 5)+3*u 2-(dispA1 z*u 0+dispB1 z*u 8) := by
  let x := shiftArgs z u
  have h0 : x 0=u 0 := rfl
  have h2 : x 2=u 2 := rfl
  have h5 : x 5=u 5 := rfl
  have h8 : x 8=u 8 := rfl
  have h10 : x 10=z 30 := rfl
  have h12 : x 12=z 27 := rfl
  have h13 : x 13=z 28 := rfl
  have h14 : x 14=z 25 := rfl
  have h15 : x 15=z 26 := rfl
  have h16 : x 16=z 23 := rfl
  have h17 : x 17=z 24 := rfl
  have h19 : x 19=z 21 := rfl
  have h24 : x 24=z 17 := rfl
  have h33 : x 33=z 13 := rfl
  have h36 : x 36=z 16 := rfl
  have h37 : x 37=shiftMissing z := rfl
  have h40 : x 40=z 20 := rfl
  change evalR 41 x rawResidue10=_
  rw [shift_eval10,shiftEval10,h0,h2,h5,h8,h10,h12,h13,h14,h15,h16,h17,h19,h24,h33,h36,h37,h40,
    dispJ,dispJ1,dispJConst,dispA1,dispB1]
  ring

#print axioms dispA0
#print axioms dispB0
#print axioms dispF1
#print axioms dispFConst
#print axioms dispA1
#print axioms dispB1
#print axioms dispJ1
#print axioms dispJConst
#print axioms dispF
#print axioms dispJ
#print axioms shift_args_row0
#print axioms shift_args_row8
#print axioms shift_args_row10
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

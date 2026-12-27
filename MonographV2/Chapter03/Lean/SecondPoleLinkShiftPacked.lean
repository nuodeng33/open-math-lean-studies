import ShiftLabel.Rows
import Mathlib.Tactic

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

/-- Unroll the radix-64 exponent at each coordinate into individual
factors. The kernel checks each concrete coefficient list below. -/
def shiftFactors : ℕ→ℕ→ℕ→List ℕ
  | 0,_,_ => []
  | n+1,i,m => List.replicate (m%64) i ++ shiftFactors n (i+1) (m/64)

omit [CharZero E] in
theorem shift_factors_sound (x : ℕ→E) : ∀ n i m, evalMKey x n i m=
    ((shiftFactors n i m).map x).prod
  | 0,_,_ => rfl
  | n+1,i,m => by
    rw [evalMKey,shiftFactors,List.map_append,List.prod_append,List.map_replicate,
      List.prod_replicate,shift_factors_sound x n (i+1) (m/64)]

def shiftCollect (p : RP) := p.map (fun u => (u.2,shiftFactors 41 0 u.1))

def shiftFactorsValue (x : ℕ→E) : List (ℚ × List ℕ)→E
  | [] => 0
  | (a,l)::tail => algebraMap ℚ E a*(l.map x).prod+shiftFactorsValue x tail

theorem shift_collect_sound (x : ℕ→E) :
    ∀ p : RP, evalR 41 x p=shiftFactorsValue x (shiftCollect p)
  | [] => rfl
  | (m,a)::p => by
    rw [evalR,shift_factors_sound,shift_collect_sound x p]
    rfl

#print axioms shiftFactors
#print axioms shift_factors_sound
#print axioms shiftCollect
#print axioms shiftFactorsValue
#print axioms shift_collect_sound

def shiftEval2 (x : ℕ→E) :=
    (-16*x 13*x 13*x 13)+
    (2/3*x 13*x 13*x 14)+
    (32*x 13*x 17)+
    (-2/3*x 14*x 17)+
    (-1*x 13*x 19)+
    (16*x 13*x 13*x 24)+
    (-16*x 17*x 24)+
    (1*x 19*x 24)+
    (-24*x 13*x 24*x 24)+
    (-1*x 14*x 24*x 24)+
    (40*x 24*x 24*x 24)+
    (1*x 37)+
    (-16*x 40)

theorem shift_eval2 (x : ℕ→E) : evalR 41 x rawResidue2=shiftEval2 x := by
  rw [shift_collect_sound,show shiftCollect rawResidue2=
    [(-16,[13,13,13]),
     (2/3,[13,13,14]),
     (32,[13,17]),
     (-2/3,[14,17]),
     (-1,[13,19]),
     (16,[13,13,24]),
     (-16,[17,24]),
     (1,[19,24]),
     (-24,[13,24,24]),
     (-1,[14,24,24]),
     (40,[24,24,24]),
     (1,[37]),
     (-16,[40])] by decide +kernel]
  norm_num [shiftFactorsValue,shiftEval2,map_div₀]
  ring

#print axioms shiftEval2
#print axioms shift_eval2

def shiftEval8 (x : ℕ→E) :=
    (-1*x 2)+
    (-3*x 5*x 5)+
    (-2*x 5*x 13*x 13)+
    (2*x 5*x 17)+
    (6*x 5*x 13*x 24)+
    (-2*x 13*x 17*x 24)+
    (-6*x 5*x 24*x 24)+
    (3*x 13*x 13*x 24*x 24)+
    (3*x 17*x 24*x 24)+
    (-9*x 13*x 24*x 24*x 24)+
    (7*x 24*x 24*x 24*x 24)+
    (-1*x 36)+
    (1*x 13*x 40)+
    (-1*x 24*x 40)

theorem shift_eval8 (x : ℕ→E) : evalR 41 x rawResidue8=shiftEval8 x := by
  rw [shift_collect_sound,show shiftCollect rawResidue8=
    [(-1,[2]),
     (-3,[5,5]),
     (-2,[5,13,13]),
     (2,[5,17]),
     (6,[5,13,24]),
     (-2,[13,17,24]),
     (-6,[5,24,24]),
     (3,[13,13,24,24]),
     (3,[17,24,24]),
     (-9,[13,24,24,24]),
     (7,[24,24,24,24]),
     (-1,[36]),
     (1,[13,40]),
     (-1,[24,40])] by decide +kernel]
  norm_num [shiftFactorsValue,shiftEval8,map_div₀]
  ring

#print axioms shiftEval8
#print axioms shift_eval8

def shiftEval0 (x : ℕ→E) :=
    (16*x 0*x 13*x 13)+
    (-28*x 8*x 10*x 13*x 13)+
    (2/3*x 8*x 12*x 13*x 13)+
    (4/3*x 8*x 10*x 13*x 14)+
    (32*x 8*x 13*x 15)+
    (-2/3*x 8*x 14*x 15)+
    (-1*x 8*x 13*x 16)+
    (-16*x 0*x 17)+
    (12*x 8*x 10*x 17)+
    (-2/3*x 8*x 12*x 17)+
    (-16*x 8*x 18)+
    (1*x 0*x 19)+
    (-5/8*x 8*x 10*x 19)+
    (-48*x 0*x 13*x 24)+
    (14*x 8*x 10*x 13*x 24)+
    (-2*x 0*x 14*x 24)+
    (-3/4*x 8*x 10*x 14*x 24)+
    (-16*x 8*x 15*x 24)+
    (1*x 8*x 16*x 24)+
    (120*x 0*x 24*x 24)+
    (-1*x 8*x 12*x 24*x 24)+
    (1*x 8*x 39)

theorem shift_eval0 (x : ℕ→E) : evalR 41 x rawResidue0=shiftEval0 x := by
  rw [shift_collect_sound,show shiftCollect rawResidue0=
    [(16,[0,13,13]),
     (-28,[8,10,13,13]),
     (2/3,[8,12,13,13]),
     (4/3,[8,10,13,14]),
     (32,[8,13,15]),
     (-2/3,[8,14,15]),
     (-1,[8,13,16]),
     (-16,[0,17]),
     (12,[8,10,17]),
     (-2/3,[8,12,17]),
     (-16,[8,18]),
     (1,[0,19]),
     (-5/8,[8,10,19]),
     (-48,[0,13,24]),
     (14,[8,10,13,24]),
     (-2,[0,14,24]),
     (-3/4,[8,10,14,24]),
     (-16,[8,15,24]),
     (1,[8,16,24]),
     (120,[0,24,24]),
     (-1,[8,12,24,24]),
     (1,[8,39])] by decide +kernel]
  norm_num [shiftFactorsValue,shiftEval0,map_div₀]
  ring

#print axioms shiftEval0
#print axioms shift_eval0

def shiftEval10 (x : ℕ→E) :=
    (3*x 2)+
    (9*x 5*x 5)+
    (24*x 0*x 13)+
    (-7*x 8*x 10*x 13)+
    (-10*x 5*x 13*x 13)+
    (1*x 0*x 14)+
    (3/8*x 8*x 10*x 14)+
    (8*x 8*x 15)+
    (-1/2*x 8*x 16)+
    (10*x 5*x 17)+
    (16*x 13*x 13*x 17)+
    (-2/3*x 13*x 14*x 17)+
    (-16*x 17*x 17)+
    (-1*x 5*x 19)+
    (1*x 17*x 19)+
    (-120*x 0*x 24)+
    (1*x 8*x 12*x 24)+
    (30*x 5*x 13*x 24)+
    (-32*x 13*x 13*x 13*x 24)+
    (2*x 5*x 14*x 24)+
    (4/3*x 13*x 13*x 14*x 24)+
    (38*x 13*x 17*x 24)+
    (-4/3*x 14*x 17*x 24)+
    (-2*x 13*x 19*x 24)+
    (-102*x 5*x 24*x 24)+
    (47*x 13*x 13*x 24*x 24)+
    (7*x 17*x 24*x 24)+
    (2*x 19*x 24*x 24)+
    (-93*x 13*x 24*x 24*x 24)+
    (-5/3*x 14*x 24*x 24*x 24)+
    (99*x 24*x 24*x 24*x 24)+
    (-1*x 33)+
    (11*x 36)+
    (1*x 24*x 37)+
    (-11*x 13*x 40)+
    (2/3*x 14*x 40)+
    (-21*x 24*x 40)

theorem shift_eval10 (x : ℕ→E) : evalR 41 x rawResidue10=shiftEval10 x := by
  rw [shift_collect_sound,show shiftCollect rawResidue10=
    [(3,[2]),
     (9,[5,5]),
     (24,[0,13]),
     (-7,[8,10,13]),
     (-10,[5,13,13]),
     (1,[0,14]),
     (3/8,[8,10,14]),
     (8,[8,15]),
     (-1/2,[8,16]),
     (10,[5,17]),
     (16,[13,13,17]),
     (-2/3,[13,14,17]),
     (-16,[17,17]),
     (-1,[5,19]),
     (1,[17,19]),
     (-120,[0,24]),
     (1,[8,12,24]),
     (30,[5,13,24]),
     (-32,[13,13,13,24]),
     (2,[5,14,24]),
     (4/3,[13,13,14,24]),
     (38,[13,17,24]),
     (-4/3,[14,17,24]),
     (-2,[13,19,24]),
     (-102,[5,24,24]),
     (47,[13,13,24,24]),
     (7,[17,24,24]),
     (2,[19,24,24]),
     (-93,[13,24,24,24]),
     (-5/3,[14,24,24,24]),
     (99,[24,24,24,24]),
     (-1,[33]),
     (11,[36]),
     (1,[24,37]),
     (-11,[13,40]),
     (2/3,[14,40]),
     (-21,[24,40])] by decide +kernel]
  norm_num [shiftFactorsValue,shiftEval10,map_div₀]
  ring

#print axioms shiftEval10
#print axioms shift_eval10

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

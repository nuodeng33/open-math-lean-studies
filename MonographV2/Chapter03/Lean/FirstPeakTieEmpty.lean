import FirstPeakTieNumbers5
import FirstPeakTieNumbers6
import FirstPeakTieNumbers7
import BReflection.BalancedConstantPole

/-! Exclude the tied constant pole from its eight residual polynomial conditions. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open MF25.ReflectionSixthPacket Source
namespace Tie
variable {K : Type} [Field K] [CharZero K]

theorem impossible (x : ℕ → K) (hx : x 0^(0+1)=0) (hb : x 1≠0)
    (h : Eight (base x) (x 6) (x 7)) : False :=
  balanced_constant_pole_prefix_impossible (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 hb
    (answer0 x hx h) (answer1 x hx h) (answer2 x hx h) (answer3 x hx h)
    (answer4 x hx h) (answer5 x hx h) (answer6 x hx h) (answer7 x hx h)

def encode (w : RowInput K) (ξ η : K) : ℕ → K
  | 1 => w.b
  | 2 => w.d
  | 3 => w.f
  | 4 => w.g
  | 5 => w.t
  | 6 => ξ
  | 7 => η
  | _ => 0

theorem empty (w : RowInput K) (ξ η : K)
    (ha : w.a=1) (hb : w.b≠0) (hx : w.x=0) (hu : w.u=0)
    (hc : w.c=0) (hs : w.s=0) (hr : w.r=0)
    (h : Eight (trial (X^32) w 0) ξ η) : False := by
  let y := encode w ξ η
  have z : y 0^(0+1)=0 := by rw [pow_one];rfl
  have w' : data y=w := by
    cases w
    simp only at ha hx hu hc hs hr
    simp only [data,y,encode,ha,hx,hu,hc,hs,hr]
  refine impossible y z hb ?_
  rw [base,w']
  exact h

#print axioms impossible
#print axioms empty
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

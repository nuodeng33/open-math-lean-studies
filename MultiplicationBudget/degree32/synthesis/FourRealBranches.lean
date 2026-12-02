import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact equality of the four rational 33-parameter B circuits.
The four modular Jacobians are checked separately in four_real_branches.py. -/

namespace MF25.FourRealBranches
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable {K : Type*} [Field K] [CharZero K]

def wire (t : ℕ → K) (x : K) : K :=
  let q2 := x*x
  let q4 := q2*(q2+t 0*x)
  let q8 := (q4+(t 1+1)*q2+t 2*x)*(q4+t 1*q2+t 3*x)
  let q12 := (q8+t 4*x+t 5*q2+t 6*q4)*(q4+t 7*x+t 8*q2)
  let q20 := (q12+t 9*x+t 10*q2+t 11*q4+t 12*q8)*(q8+t 13*x+t 14*q2+t 15*q4)
  let q32 := (q20+t 16*x+t 17*q2+t 18*q4+t 19*q8+t 20*q12)*
             (q12+t 21*x+t 22*q2+t 23*q4+t 24*q8)
  t 25+t 26*x+t 27*q2+t 28*q4+t 29*q8+t 30*q12+t 31*q20+t 32*q32

def first (e : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | 2 => -4*e
  | 3 => 6*e
  | 4 => 14/5*e
  | 5 => 726/25
  | 6 => -56/25
  | 7 => -3*e
  | 8 => -1
  | 9 => 2*e
  | 10 => 1604/25
  | 11 => 564/25
  | 12 => 56/25
  | 13 => 6*e
  | 14 => 18
  | 15 => -4
  | 16 => -18*e
  | 17 => 3012/25
  | 18 => 2092/25
  | 19 => 68/25
  | 20 => 3
  | 21 => -9*e
  | 22 => -171/25
  | 23 => 639/25
  | 24 => 6/25
  | 25 => -72
  | 26 => 0
  | 27 => 20124/25
  | 28 => 4884/25
  | 29 => 336/25
  | 30 => 6
  | 31 => 6
  | 32 => 1
  | _ => 0
def second (e : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | 2 => -4*e
  | 3 => 6*e
  | 4 => 14/5*e
  | 5 => 726/25
  | 6 => -56/25
  | 7 => -3*e
  | 8 => -1
  | 9 => -9*e
  | 10 => -171/25
  | 11 => 639/25
  | 12 => 6/25
  | 13 => 6*e
  | 14 => 18
  | 15 => -4
  | 16 => 9*e
  | 17 => 2187/25
  | 18 => 1317/25
  | 19 => 168/25
  | 20 => 3
  | 21 => 2*e
  | 22 => 1604/25
  | 23 => 564/25
  | 24 => 56/25
  | 25 => -72
  | 26 => 0
  | 27 => 20124/25
  | 28 => 4884/25
  | 29 => 336/25
  | 30 => 6
  | 31 => -4
  | 32 => 1
  | _ => 0

def octic (x : K) := x^8+3*x^6+2*x^5-2*x^4+8*x^3-6*x^2+6*x+3
def quartic (x : K) := x^4-x^2+x+2
def target (x : K) :=
   octic x*octic (-x)*quartic x*quartic (-x)*(x^8+3*x^6-2)

omit [CharZero K] in theorem target_even (x : K) : target (-x) = target x := by
  unfold target
  simp only [neg_neg]
  ring

theorem first_pos (x : K) : wire (first 1) x = target x := by
  norm_num [wire, first, target, octic, quartic]
  ring

theorem first_neg (x : K) : wire (first (-1)) x = target x := by
  norm_num [wire, first, target, octic, quartic]
  ring

theorem second_pos (x : K) : wire (second 1) x = target x := by
  norm_num [wire, second, target, octic, quartic]
  ring

theorem second_neg (x : K) : wire (second (-1)) x = target x := by
  norm_num [wire, second, target, octic, quartic]
  ring

#print axioms MF25.FourRealBranches.first_pos
#print axioms MF25.FourRealBranches.first_neg
#print axioms MF25.FourRealBranches.second_pos
#print axioms MF25.FourRealBranches.second_neg

end MF25.FourRealBranches

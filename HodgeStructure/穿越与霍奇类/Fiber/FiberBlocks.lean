import FiberCounts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
namespace TraceLimit

variable {F : Type*} [Field F] [CharZero F]

abbrev Local (F : Type*) := Fin 4 → F

def rot (x : Local F) : Local F := ![x 3,x 2,-x 1,-x 0]
def dir0 (x : Local F) : Local F := ![x 1,-x 0,x 3,-x 2]
def dir1 (x : Local F) : Local F := ![x 2,-x 3,-x 0,x 1]
def parity (x : Local F) : Local F := ![x 0,-x 1,-x 2,x 3]
def hop (x : Local F) : Local F := ![x 1,x 0,x 3,x 2]
def leap (x : Local F) : Local F := ![x 2,-x 3,x 0,-x 1]

def left (j : F) : Local F := ![1,0,0,-j]
def right (j : F) : Local F := ![0,j,1,0]

def pair (x y : Local F) : F := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3

def mixed (j : F) (p : Local F → Local F) :=
  pair (left (-j)) (p (left j)) * pair (right (-j)) (p (right j)) -
    pair (left (-j)) (p (right j)) * pair (right (-j)) (p (left j))

def pure (j : F) :=
  pair (left j) (dir1 (right j)) * pair (left (-j)) (dir1 (right (-j))) +
  pair (left j) (dir0 (right j)) * pair (left (-j)) (dir0 (right (-j)))

omit [CharZero F] in
theorem unitSlot (j : F) (hj : j*j = -1) :
    pair (left j) (dir1 (right j)) = 2 := by
  simp [pair,left,right,dir1,hj]
  ring

omit [CharZero F] in
theorem pureSlot (j : F) (hj : j*j = -1) : pure j = 8 := by
  simp [pure,pair,left,right,dir0,dir1,hj]
  linear_combination -4 * hj

omit [CharZero F] in
theorem lowSlots (j : F) (hj : j*j = -1) :
    -mixed j rot = 4 ∧ mixed j (parity ∘ rot) = 4 ∧
    mixed j (hop ∘ rot) = 4 ∧ mixed j (leap ∘ rot) = 4 := by
  simp [mixed,pair,left,right,rot,parity,hop,leap,hj]
  repeat' apply And.intro
  all_goals first | ring1 | linear_combination -4 * hj

end TraceLimit

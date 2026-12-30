import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KSFinal
namespace RealPairs

abbrev Coord := Fin 8 → ℚ

/-- Normalized trace of −N on the quaternion algebra with parameters
−1 and √2. The real basis is written over 1, √2. -/
def quaternion (x : Coord) : ℚ :=
  -(x 0)^2 - 2*(x 1)^2 - (x 2)^2 - 2*(x 3)^2 + 4*x 4*x 5 + 4*x 6*x 7

def split (x : Coord) : ℚ :=
  -(x 0)^2 - (x 1)^2 - (x 2)^2 - (x 3)^2 +
    (x 4)^2 - (x 5)^2 + (x 6)^2 - (x 7)^2

/-- 2×2 sums and differences realize the fixed eight-dimensional carrier. -/
def forward (x : Coord) : Coord :=
  ![x 0, x 1+x 3, x 2, x 1-x 3, x 4+x 5, x 4-x 5, x 6+x 7, x 6-x 7]

def back (x : Coord) : Coord :=
  ![x 0, (x 1+x 3)/2, x 2, (x 1-x 3)/2, (x 4+x 5)/2, (x 4-x 5)/2,
    (x 6+x 7)/2, (x 6-x 7)/2]

def carrier : Coord ≃ₗ[ℚ] Coord where
  toFun := forward
  invFun := back
  left_inv x := by funext i; fin_cases i <;> simp [forward,back]
  right_inv x := by funext i; fin_cases i <;> simp [forward,back] <;> ring
  map_add' x y := by funext i; fin_cases i <;> simp [forward] <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp [forward] <;> ring

theorem trace_split (x : Coord) : split (carrier x) = quaternion x := by
  change split (forward x) = _
  simp [split,forward,quaternion]
  ring

theorem pure_trace (a b r s t u : ℚ) :
    quaternion ![0,0,a,b,r,s,t,u] =
      -a^2 - 2*b^2 + 4*r*s + 4*t*u := by
  simp [quaternion]

end RealPairs
end KSFinal

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KSFinal
namespace SpinNorm

abbrev V := Fin 8 → ℚ

/-- Coordinates in 1, s, t, st for s² = 2 and t² = 7. -/
abbrev F := Fin 4 → ℚ

def mulF (x y : F) : F :=
  ![x 0 * y 0 + 2*x 1*y 1 + 7*x 2*y 2 + 14*x 3*y 3,
    x 0*y 1 + x 1*y 0 + 7*(x 2*y 3 + x 3*y 2),
    x 0*y 2 + x 2*y 0 + 2*(x 1*y 3 + x 3*y 1),
    x 0*y 3 + x 3*y 0 + x 1*y 2 + x 2*y 1]

def lam : F := ![-1,2,1,0]
def rad : F := ![3,1,0,0]

/-- Coordinates in F + uF, u² = −(3+s). Constant coefficient after
multiplication by λ and the relative norm, i.e. normalized trace. -/
def traceForm (v : V) : ℚ :=
  let x : F := ![v 0, v 1, v 2, v 3]
  let y : F := ![v 4, v 5, v 6, v 7]
  mulF lam (mulF x x + mulF rad (mulF y y)) 0

def diagForm (v : V) : ℚ :=
  -(v 0)^2 + 14*(v 1)^2 - 14*(v 2)^2 - 28*(v 3)^2 +
    (v 4)^2 - 98*(v 5)^2 - 42*(v 6)^2 - 588*(v 7)^2

def left (v : V) : V :=
  ![v 0 - 4*v 1 + v 2 - 4*v 3, -v 1 + 2*v 2 - v 3, -v 2, v 3,
    v 4 - 10*v 5 + v 6 - 10*v 7, v 5 + 2*v 6 + v 7, -v 6 - 2*v 7, 3*v 7]

def leftInv (v : V) : V :=
  ![v 0 - 4*v 1 - 7*v 2, -v 1 - 2*v 2 - v 3, -v 2, v 3,
    v 4 + 10*v 5 + 21*v 6 + 14*v 7, v 5 + 2*v 6 + v 7, -v 6 - 2*v 7/3, v 7/3]

theorem left_right (v : V) : left (leftInv v) = v := by
  funext i
  fin_cases i <;> simp [left, leftInv] <;> ring

theorem left_left (v : V) : leftInv (left v) = v := by
  funext i
  fin_cases i <;> simp [left, leftInv] <;> ring

theorem trace_diagonal (v : V) : traceForm (left v) = diagForm v := by
  simp [traceForm, mulF, left, diagForm, lam, rad]
  ring

end SpinNorm
end KSFinal

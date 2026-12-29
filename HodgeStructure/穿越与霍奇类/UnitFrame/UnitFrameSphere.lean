import UnitFrameConj
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace UnitChart

variable (s a : ℝ)

def gap := 1 + (s*a)^2
def p := s*(1+a^2) / gap s a
def q := a*(1-s^2) / gap s a
def beta := 2*s / (1+s^2)
def rho := (1-s^2) / (1+s^2)
def height (u : ℝ) := (1-u) / (1+u)
def radius := (p s a)^2 + (q s a)^2

theorem gapPos : 0 < gap s a := by unfold gap; positivity

theorem scaleCircle : (beta s)^2 + (rho s)^2 = 1 := by
  unfold beta rho
  field_simp
  ring

theorem flatCircle : height (a^2) ^ 2 + (2*a/(1+a^2))^2 = 1 := by
  unfold height
  field_simp
  ring

theorem radStep :
    1 + radius s a = (1+s^2)*(1+a^2) / gap s a := by
  unfold radius p q gap
  field_simp
  ring

theorem north : height (radius s a) = rho s * height (a^2) := by
  have h := gapPos s a
  unfold height rho
  rw [show 1 - radius s a = 2 - (1+radius s a) by ring, radStep]
  field_simp
  unfold gap
  ring

theorem positivePart :
    2*q s a/(1+radius s a) = rho s * (2*a/(1+a^2)) := by
  have h := gapPos s a
  rw [radStep]
  unfold q rho
  field_simp

theorem negativePart : 2*p s a/(1+radius s a) = beta s := by
  have h := gapPos s a
  rw [radStep]
  unfold p beta
  field_simp

theorem weightShift (n : ℕ) :
    ((1+radius s a)⁻¹)^n =
    ((1+a^2)⁻¹)^n * (gap s a / (1+s^2))^n := by
  rw [radStep,← mul_pow]
  congr 1
  rw [inv_div]
  field_simp

theorem testVector (t : ℝ) :
    (1-t^2)^2 + (-2*t)^2 = (1+t^2)^2 := by ring

end UnitChart

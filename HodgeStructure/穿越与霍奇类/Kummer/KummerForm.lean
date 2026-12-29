import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace CurveLift

/-- Eight times the positive form on the projection. -/
def cost (a u z r s d : ℤ) :=
  8 * (u^2 + z^2 - a*(u+3*z-7*a) + r*s) + d^2

def norm6 (r a u z : ℤ) :=
  6*r^2 - 28*r*a + 2*r*u + 6*r*z + 42*a^2 - 6*a*u - 18*a*z + 6*u^2 + 6*z^2

theorem scaledForm (a u z r s d : ℤ) (hd : d = -14*a+u+3*z+3*(r-s)) :
    12 * cost a u z r s d = norm6 (4*r-3*d) (4*a-d) (4*u) (4*z) := by
  rw [hd]
  unfold cost norm6
  ring

theorem boundA (r a u z : ℤ) : 108*a^2 ≤ 13*norm6 r a u z := by
  have h : 30*(13*norm6 r a u z - 108*a^2) =
      65*(6*r-14*a+u+3*z)^2 + (20*a-13*u-39*z)^2 + 234*(3*u-z)^2 := by
    unfold norm6
    ring
  linarith only [h, sq_nonneg (6*r-14*a+u+3*z), sq_nonneg (20*a-13*u-39*z),
    sq_nonneg (3*u-z)]

theorem boundU (r a u z : ℤ) : 108*u^2 ≤ 19*norm6 r a u z := by
  have h : 42*(19*norm6 r a u z - 108*u^2) =
      133*(6*r-14*a+u+3*z)^2 + 38*(14*a-u-3*z)^2 + 9*(3*u-19*z)^2 := by
    unfold norm6
    ring
  linarith only [h, sq_nonneg (6*r-14*a+u+3*z), sq_nonneg (14*a-u-3*z),
    sq_nonneg (3*u-19*z)]

theorem boundZ (r a u z : ℤ) : 12*z^2 ≤ 3*norm6 r a u z := by
  have h : 14*(3*norm6 r a u z - 12*z^2) =
      7*(6*r-14*a+u+3*z)^2 + 2*(14*a-u-3*z)^2 + 3*(9*u-z)^2 := by
    unfold norm6
    ring
  linarith only [h, sq_nonneg (6*r-14*a+u+3*z), sq_nonneg (14*a-u-3*z),
    sq_nonneg (9*u-z)]

theorem threeBounds (a u z r s d : ℤ) (hd : d = -14*a+u+3*z+3*(r-s)) :
    9*(4*a-d)^2 ≤ 13*cost a u z r s d ∧ 144*u^2 ≤ 19*cost a u z r s d ∧
    16*z^2 ≤ 3*cost a u z r s d := by
  have h := scaledForm a u z r s d hd
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h, boundA (4*r-3*d) (4*a-d) (4*u) (4*z)]
  · linarith only [h, boundU (4*r-3*d) (4*a-d) (4*u) (4*z)]
  · linarith only [h, boundZ (4*r-3*d) (4*a-d) (4*u) (4*z)]

end CurveLift

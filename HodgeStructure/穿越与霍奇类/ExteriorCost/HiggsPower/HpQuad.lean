import HpMinimum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace HiggsPower

variable {K : Type*} [Field K]

def energy (t x : K) : K := t*x^3+x+1
def slope (r : K) : K := r-r^3
def remnant (r y z : K) : K := z^2-r^3*y^2-1+r^3
def form (r s y z w : K) : K :=
  slope s*z^2 - slope r*w^2 + (slope r*s^3-slope s*r^3)*y^2 +
      slope s*(r^3-1)-slope r*(s^3-1)

theorem cone (r s y z w : K) :
    form r s y z w = slope s * remnant r y z - slope r * remnant s y w := by
  unfold form remnant
  ring

theorem rationalPoint (r s : K) : form r s 1 1 1 = 0 := by
  rw [cone]
  simp [remnant]

theorem row (r t x y z : K) (e : y^2 = energy t x) :
    z^2 = energy t (r*x) ↔ remnant r y z = slope r * x := by
  unfold remnant slope
  rw [e]
  unfold energy
  constructor
  · intro u; rw [u]; ring
  · intro h; linear_combination h

theorem reverse (x y : K) (h : x ≠ 0) :
    y^2 = energy ((y^2-x-1)/x^3) x := by
  unfold energy
  field_simp
  ring

end HiggsPower

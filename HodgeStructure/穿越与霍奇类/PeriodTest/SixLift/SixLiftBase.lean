import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SixLift

variable {R : Type*} [CommRing R]

structure Box (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace Box

def mul (N M : Box R) : Box R :=
  ⟨N.a * M.a + N.b * M.c, N.a * M.b + N.b * M.d,
    N.c * M.a + N.d * M.c, N.c * M.b + N.d * M.d⟩

def scale (s : R) (M : Box R) : Box R :=
  ⟨s*M.a, s*M.b, s*M.c, s*M.d⟩

def det (M : Box R) : R := M.a*M.d - M.b*M.c
def tr (M : Box R) : R := M.a+M.d
def value (M : Box R) (r : R) : R := M.a+M.b*r
def hit (M : Box R) (r : R) : R := M.c+M.d*r-r*M.value r

theorem det_mul (N M : Box R) : (N.mul M).det = N.det*M.det := by
  unfold det mul
  dsimp only
  ring

theorem det_scale (s : R) (M : Box R) : (M.scale s).det = s^2*M.det := by
  unfold det scale
  dsimp only
  ring

theorem value_square (M : Box R) (r : R) (ht : M.tr = 0) (he : M.hit r = 0) :
    (M.value r)^2 = -M.det := by
  unfold tr at ht
  unfold hit value at he
  unfold value det
  linear_combination (M.a+M.b*r)*ht - M.b*he

end Box

/-- All formulas use multiplication, including inverses supplied as parameters. -/
def pencil (s b g l k x y z u t : R) : Box R :=
  let N : Box R := ⟨t+(x-z),1,0,t+u⟩
  let M : Box R := ⟨t+(y-z),0,b,t+l*x⟩
  let P : Box R := ⟨t-(z+u),1,0,t+k*y⟩
  let G : Box R := ⟨1,g,z+u,-1⟩
  (((N.mul M).mul P).mul G).scale s

def six (l k x y z u t : R) : R :=
  (t+(x-z))*(t+u)*(t+(y-z))*(t+l*x)*(t-(z+u))*(t+k*y)

def level (l k x y z : R) : R := z+(l-1)*x+(k-1)*y

end SixLift

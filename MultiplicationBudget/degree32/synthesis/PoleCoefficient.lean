import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first five reciprocal coefficients used at the unbounded half difference. -/
namespace MF25.PoleCoefficient
variable {K : Type*} [Field K] [CharZero K]

def r₂ (e g : K) : K := e*(e+1)/2-e*g
def r₃ (e g t : K) : K := -e*t+e*(e+1)*g-e*(e+1)*(e+2)/6
def r₄ (e g t : K) : K :=
  e*(e+1)/2*(g^2+2*t)-e*(e+1)*(e+2)/2*g+e*(e+1)*(e+2)*(e+3)/24

/-- The expressions for e=1 are the reciprocal through degree four. -/
theorem first_inverse (g t : K) :
    r₂ 1 g - 1 + g = 0 ∧
    r₃ 1 g t + r₂ 1 g - g + t = 0 ∧
    r₄ 1 g t + r₃ 1 g t + g*r₂ 1 g - t = 0 := by
  unfold r₂ r₃ r₄
  constructor
  · ring
  constructor <;> ring

/-- Incrementing the exponent corresponds to one more division by
1+z+g z²+t z³. This proves the finite recurrence used for e=2,3 as well. -/
theorem next_inverse (e g t : K) :
    r₂ (e+1) g - (e+1) + g = r₂ e g ∧
    r₃ (e+1) g t + r₂ (e+1) g - g*(e+1) + t = r₃ e g t ∧
    r₄ (e+1) g t + r₃ (e+1) g t + g*r₂ (e+1) g - t*(e+1) = r₄ e g t := by
  unfold r₂ r₃ r₄
  constructor
  · ring
  constructor <;> ring

theorem finite_head (A B k l t : K) :
    let g := (1-t)/2
    let χ := A*l+B*k-2*k*l
    let d := A+k
    let j := B+l
    let i := (A-k-t*k)/2
    let o := (B-l-t*l)/2
    let b := χ+A*l+B*k
    let p := 2*b+2*d*j+2*A*j+2*B*d+χ
    p*r₄ 1 g t -
      (χ*r₃ 2 g t + b*r₄ 2 g t +
       (3*A+2*k)*(o*r₂ 2 g + B*r₃ 2 g t + j*r₄ 2 g t) +
       (3*B+2*l)*(i*r₂ 2 g + A*r₃ 2 g t + d*r₄ 2 g t)) +
      2*(i*o-3*(i*B+A*o)+(i*j+A*B+d*o)*r₂ 3 g +
         (A*j+d*B)*r₃ 3 g t+d*j*r₄ 3 g t)
        = -(2*k-A)*(2*l-B)/2 := by
  dsimp only
  unfold r₂ r₃ r₄
  ring

#print axioms first_inverse
#print axioms next_inverse
#print axioms finite_head
end MF25.PoleCoefficient

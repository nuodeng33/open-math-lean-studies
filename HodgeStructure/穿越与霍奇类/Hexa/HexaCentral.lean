import HexaTransform
import Mathlib.Tactic.LinearCombination

namespace HodgeSix

def line (a b u z : ℚ) : Form := ⟨a,z,u,-u,z,b⟩
def negSeven := line 1 (-7) 0 0
def ample := line 2 14 1 3
def normLine := line 0 1 1 0
def third := line 3 (-3) 1 (-2)

def onPairs (d : Form) (x y u v X Y U V : ℚ) : ℚ :=
  d.xy*(x*Y-y*X) + d.xu*(x*U-u*X) + d.xv*(x*V-v*X) +
  d.yu*(y*U-u*Y) + d.yv*(y*V-v*Y) + d.uv*(u*V-v*U)

-- Columns of the real form of [[3,1-2i],[0,1+i]].
def along (d : Form) : Form :=
  ⟨onPairs d 3 0 0 0 0 3 0 0, onPairs d 3 0 0 0 1 (-2) 1 1,
   onPairs d 3 0 0 0 2 1 (-1) 1, onPairs d 0 3 0 0 1 (-2) 1 1,
   onPairs d 0 3 0 0 2 1 (-1) 1, onPairs d 1 (-2) 1 1 2 1 (-1) 1⟩

theorem degree (z w : Form) : wedge (along z) (along w) = 18*wedge z w := by
  simp only [wedge,along,onPairs]
  ring

theorem inputs :
    wedge negSeven negSeven = -14 ∧ wedge ample ample = 36 ∧
    wedge negSeven ample = 0 ∧ wedge normLine ample = 0 ∧
    wedge normLine negSeven = 1 ∧ (-14 : ℚ)-2*3*(-3)=4 := by
  norm_num [wedge,line,negSeven,ample,normLine]

theorem third_line : along negSeven = scale 3 third ∧
    wedge third third = -28 ∧ along ample = line 18 18 0 0 := by
  norm_num [along,onPairs,negSeven,third,ample,scale,wedge,line,Form.mk.injEq]

theorem twist : 18*(-3 : ℚ) - wedge (along negSeven) third + 3*wedge third third/2 = -12 := by
  obtain ⟨ha,_,_⟩ := third_line
  rw [ha]
  norm_num [scale,wedge,third,line]

theorem shifted :
    (-3 : ℚ)*2^4/12 = -12/3 ∧
    (-12 : ℚ)*(-1) = 12 ∧ (18:ℚ)*2/3=12 := by
  norm_num

theorem bound (a b x y : ℚ) (h : 2*b+14*a-2*x-6*y=0) :
    -(a*b-x^2-y^2) = (x-a/2)^2 + (y-3*a/2)^2 + 9*a^2/2 := by
  linear_combination (-a/2) * h

theorem noWall (a b x y : ℚ) (h : 2*b+14*a-2*x-6*y=0)
    (ha : 1 ≤ a^2) : 4 < -(a*b-x^2-y^2) := by
  rw [bound a b x y h]
  linarith [sq_nonneg (x-a/2),sq_nonneg (y-3*a/2)]

end HodgeSix

import DivisorProbeCommon
import Mathlib.Tactic.Abel

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {A : Type*} [AddCommGroup A]

theorem stable_lift {x e f k q t m z : A}
    (hx : x = e-f) (hf : f+q = m) (h : k+m = t) (hz : z = e+q+k) :
    z = x + t := by
  rw [hz,hx,← h,← hf]
  abel

theorem rank_pair {x a b h v t u : A}
    (ha : a = x+t) (ht : u = t-v-v) (h₁ : b = a-h) :
    b + (h-u) = x+v+v := by
  rw [h₁,ha,ht]
  abel

end DivisorProbe

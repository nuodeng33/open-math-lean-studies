import RootWindowReady

namespace RootWindow

open Finset
open scoped Classical

theorem root_bound {N a b d s X Y Z : ℕ}
    (hn : N = a + b + d + 2*s)
    (hy : Y ≤ 2*a + b + d + 3*s) (hz : Z + X ≤ Y)
    (pay : Z + (b+d+s+1) ≤ N → 3 ∣ (2:ℕ)^(b+d+s)) :
    X ≤ N := by
  by_contra! h
  exact odd_payment _ (pay (overshoot (budget hn hy hz) h))

end RootWindow

import TwinRowsAvoid

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

theorem regular_jump (y v : H) (i : P) (he : Int.fract (read f a y i) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, Int.fract (read f a (y+t • v) i) ≠ 0 ∧
        Int.fract (read f a (y+t • (-v)) i) ≠ 0 ∧
        Int.fract (read f a (y+t • v) i) - Int.fract (read f a (y+t • (-v)) i)
          = (2*t)* f i v := by
  filter_upwards [near he (f i v), near he (f i (-v))] with t h k
  rw [along,along]
  refine ⟨h.2,k.2,?_⟩
  rw [h.1,k.1,map_neg]
  ring

theorem single_jump (y v : H) (p : P) (he : read f a y p = 0)
    (hv : f p v = 1) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Int.fract (read f a (y+t • v) p) ≠ 0 ∧
    Int.fract (read f a (y+t • (-v)) p) ≠ 0 ∧
    Int.fract (read f a (y+t • v) p) - Int.fract (read f a (y+t • (-v)) p)
      = (2*t)* f p v - 1 := by
  rw [along,along,he,map_neg,hv,mul_one,mul_neg,mul_one,zero_add,zero_add]
  exact ⟨(cross_pos ht ht').2,(cross_neg ht ht').2,by
    rw [(cross_pos ht ht').1,(cross_neg ht ht').1]; ring⟩

end TwinRows

import PivotSupply

namespace Pivot

variable {R : Type*} [CommRing R] {P : Supply R} {m a b : R}
variable {v c : R}

theorem div_unit {x y z : R} (hz : IsUnit z) (h : x ∣ z*y) : x ∣ y := by
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hz
  obtain ⟨q,hq⟩ := h
  refine ⟨d*q,?_⟩
  linear_combination d * hq - y * hd

def front (P : Supply R) (t : Pt R) : Prop := ∃ v, P.hit t.x t.y v t.z

def side (P : Supply R) (t : Pt R) : Prop := ∃ x, P.hit x t.x t.y t.z

theorem finish (h : sound P m a b) (g : ∀ t, front P t)
    (z : ∀ v, m ∣ 5*v → P.hit 0 0 v 0) : covers P m a b := by
  intro x y v c ht
  obtain ⟨w,hw⟩ := g ⟨x,y,c⟩
  change P.hit x y w c at hw
  have hd : m ∣ 5*(v-w) := by
    simpa [legal] using gap ht (h hw)
  apply rewrite_hit (P.plus hw (z _ hd)) <;> ring

theorem finish_unit (h : sound P m a b) (g : ∀ t, front P t)
    (u : IsUnit (5:R)) (z : P.hit 0 0 m 0) : covers P m a b := by
  apply finish h g
  intro v hv
  obtain ⟨d,hd⟩ := div_unit u hv
  apply rewrite_hit (P.scale d z) <;> first | ring | rw [hd,mul_comm]

end Pivot

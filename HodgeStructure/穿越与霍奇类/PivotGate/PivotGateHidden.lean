import PivotGateCorner

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}
variable {T : Type*} [Ring T] (ρ : R →+* T)

theorem good_source (hq : q*q=q) (hr : ρ e=0)
    (hxy : ∃ x y : R, e=x*q*y) (he : e*e=e) : Pass ρ q e := by
  obtain ⟨x,y,heq⟩ := hxy
  apply pass (b:=x) (a:=y) ρ he hq hr (n:=1)
  rw [pow_one,error, mul_assoc e x, mul_assoc e (x*q), ← heq,he,he,sub_self]

end PivotGate

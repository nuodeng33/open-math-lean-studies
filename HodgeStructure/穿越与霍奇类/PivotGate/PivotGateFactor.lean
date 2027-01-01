import PivotGateExact

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}

theorem insert (he : e*e=e) {x y : R} (hf : x*y=e) :
    e=x*(y*e*x)*y := by
  rw [← mul_assoc x,← mul_assoc x,hf,he,mul_assoc,hf,he]

theorem middle {x y : R}
    (hx : x*q=x) (hy : q*y=y) (hf : x*y=e) (hex : e*x=x) :
    let p := y*e*x
    p*p=p ∧ p*q=p ∧ q*p=p ∧ x*p*y=e := by
  dsimp
  rw [mul_assoc y,hex]
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc x,hf,hex]
  · rw [mul_assoc,hx]
  · rw [← mul_assoc,hy]
  rw [← mul_assoc x,hf,hex,hf]

end PivotGate

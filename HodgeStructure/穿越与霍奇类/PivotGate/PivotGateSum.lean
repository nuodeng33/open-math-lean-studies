import PivotGateBase

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}

theorem correct (he : e*e=e) {n : ℕ} (h : (error e b q a)^n = 0) :
    e*b*q*a*e*series (error e b q a) n = e := by
  rw [← expel he,mul_assoc,vanishing_sum h,mul_one]

theorem through (he : e*e=e) {n : ℕ} (h : (error e b q a)^n = 0) :
    ∃ l r : R, e = l*q*r := by
  exact ⟨e*b, a*e*series (error e b q a) n,
    by rw [← mul_assoc,← mul_assoc, correct he h]⟩

end PivotGate

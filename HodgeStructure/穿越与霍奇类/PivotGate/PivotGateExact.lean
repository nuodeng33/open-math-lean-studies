import PivotGateSum

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}

theorem projected (he : e*e=e) (hq : q*q=q) (hf : e=b*q*a) :
    (e*b*q)*(q*a*e) = e := by
  calc
    _ = e*(b*(q*q)*a)*e := by simp only [mul_assoc]
    _ = e := by rw [hq,← hf,he,he]

theorem ends (he : e*e=e) (hq : q*q=q) {n : ℕ} (h : (error e b q a)^n = 0) :
    ∃ x y : R, x*y=e ∧ x*q=x ∧ q*y=y ∧ e*x=x ∧ y*e=y := by
  obtain ⟨s,t,hf⟩ := through he h
  refine ⟨e*s*q,q*t*e,projected he hq hf,?_,?_,?_,?_⟩
  · rw [mul_assoc,hq]
  · rw [← mul_assoc,← mul_assoc,hq]
  · rw [← mul_assoc,← mul_assoc,he]
  rw [mul_assoc,he]

end PivotGate

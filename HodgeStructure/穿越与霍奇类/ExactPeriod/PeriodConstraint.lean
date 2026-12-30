import PeriodSlope

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}

theorem slope (h : nullRow p a j q z n k) (hq : q≠0) (hz : z≠0) :
    a ≤ padicValInt p q+padicValInt p z ∨
    gap p j q ≤ padicValInt p z := by
  have t := value_le (divisibility h) (mul_ne_zero hq (pow_ne_zero 2 hz))
  rw [product_value hq hz] at t
  simp only [gap,lift,ite_eq_right hq]
  omega

theorem first_read (h : nullRow p a j q z n k) :
    (p:ℤ)^cost p a j q ∣ 2*q*z := by
  by_cases hq : q=0
  · simp [hq]
  by_cases hz : z=0
  · simp [hz]
  apply factor
  rw [padicValInt.mul (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hq) hz,
      padicValInt.mul (by decide : (2:ℤ) ≠ 0) hq]
  have t := profile p a j q
  have u := low p a j q hq
  have s := slope h hq hz
  omega

theorem denominator (h : nullRow p a j q z n k) (drop : cost p a j q < a) :
    (p:ℤ)^(a + gap p j q) ∣ (p:ℤ)^a*z := by
  rw [pow_add]
  refine mul_dvd_mul (dvd_refl _) ?_
  by_cases hq : q=0
  · simp [gap,hq]
  by_cases hz : z=0
  · simp [hz]
  have s := slope h hq hz
  apply factor
  simp only [cost,gap,lift,ite_eq_right hq] at drop s ⊢
  omega

end Period

import PeriodConstraint

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}

def marks (p a j : ℕ) (q z k : ℤ) (d : ℕ) : Prop :=
  (p:ℤ)^d ∣ 2*q*z-(p:ℤ)^a*k ∧ (p:ℤ)^d ∣ (p:ℤ)^j ∧ (p:ℤ)^d ∣ (p:ℤ)^a*z

theorem any_marks (h : nullRow p a j q z n k) : marks p a j q z k (cost p a j q) := by
  obtain ⟨ha,hj⟩ := profile p a j q
  refine ⟨dvd_sub (first_read h) ?_,pow_dvd_pow _ hj,?_⟩
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ ha) k
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ ha) z

theorem enough (p : ℕ) [e : Fact p.Prime] (q : ℤ) (j : ℕ) :
    (p:ℤ)^j ∣ q*((p:ℤ)^gap p j q)^2 := by
  by_cases h : q=0
  · simp [h]
  apply factor
  rw [product_value h (pow_ne_zero _ (Int.natCast_ne_zero.mpr e.out.ne_zero)),power_value]
  simp only [gap,lift,ite_eq_right h]
  omega

theorem make_row (p a j : ℕ) [Fact p.Prime] (q : ℤ) :
    ∃ t, nullRow p a j q ((p:ℤ)^gap p j q) t 0 := by
  obtain ⟨v,hv⟩ := enough p q j
  refine ⟨-v,?_⟩
  unfold nullRow
  rw [hv]
  ring

end Period

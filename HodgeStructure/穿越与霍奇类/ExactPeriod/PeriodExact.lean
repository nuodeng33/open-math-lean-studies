import PeriodCharges

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}

variable {i : ℕ}

theorem power_bound (h : (p:ℤ)^i ∣ (p:ℤ)^j) : i ≤ j := by
  have t := value_le h (pow_ne_zero j (Int.natCast_ne_zero.mpr hp.out.ne_zero))
  rwa [power_value] at t

theorem added_bound (d : i ≤ a) (hq : q≠0)
    (h : (p:ℤ)^i ∣ 2*q*(p:ℤ)^(gap p j q)-(p:ℤ)^a*k) :
    i ≤ padicValInt p q + gap p j q + padicValInt p 2 := by
  have e := dvd_mul_of_dvd_left (pow_dvd_pow (p:ℤ) d) k
  have hh := dvd_add h e
  rw [sub_add_cancel] at hh
  have hn := pow_ne_zero (gap p j q) (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  have h2 : (2:ℤ)≠0 := by decide
  have f := value_le hh (mul_ne_zero (mul_ne_zero h2 hq) hn)
  rw [padicValInt.mul (mul_ne_zero h2 hq) hn,padicValInt.mul h2 hq,power_value] at f
  omega

theorem sharp (d : cost p a j q < a)
    (h : marks p a j q ((p:ℤ)^gap p j q) k i) : i ≤ cost p a j q := by
  have hj := power_bound h.2.1
  by_cases hq : q=0
  · simp only [cost,ite_eq_left hq] at d ⊢
    omega
  have hi : min i a ≤ padicValInt p q + gap p j q + padicValInt p 2 :=
    added_bound (min_le_right i a) hq
       (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) h.1)
  simp only [cost,gap,ite_eq_right hq] at d hi ⊢
  omega

end Period

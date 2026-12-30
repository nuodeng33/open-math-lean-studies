import PeriodValue

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}

def lift (j c : ℕ) := (j-c+1)/2

noncomputable def cost (p a j : ℕ) (q : ℤ) :=
  if q=0 then min a j
  else min (min a j) (padicValInt p q + lift j (padicValInt p q) + padicValInt p 2)

noncomputable def gap (p j : ℕ) (q : ℤ) := if q=0 then 0 else lift j (padicValInt p q)

def nullRow (p a j : ℕ) (q z n k : ℤ) :=
    q*z^2 + (p:ℤ)^j*n = (p:ℤ)^a*z*k

theorem profile (p a j : ℕ) (q : ℤ) :
    cost p a j q ≤ a ∧ cost p a j q ≤ j := by
  unfold cost
  split <;> omega

theorem low (p a j : ℕ) (q : ℤ) (hq : q≠0) :
    cost p a j q ≤ padicValInt p q + gap p j q + padicValInt p 2 := by
  simp only [cost,gap,ite_eq_right hq]
  omega

omit hp in
theorem divisibility (h : nullRow p a j q z n k) :
    (p:ℤ)^(min j (a+padicValInt p z)) ∣ q*z^2 := by
  have h1 : (p:ℤ)^(a+padicValInt p z) ∣ (p:ℤ)^a*z*k := by
    rw [pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) (padicValInt_dvd z)) _
  rw [←h] at h1
  apply (dvd_add_left _).mp (dvd_trans (pow_dvd_pow _ (min_le_right _ _)) h1)
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left _ _)) _

end Period

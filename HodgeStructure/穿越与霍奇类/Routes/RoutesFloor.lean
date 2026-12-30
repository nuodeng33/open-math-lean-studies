import RoutesPowers

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem half_power {z : ℤ} (d : ℕ) (hz : f d ∣ z^2) : f ((d+1)/2) ∣ z := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases t : z = 0
  · simp [t]
  have hu := ((padicValInt_dvd_iff (p:=5) d (z^2)).mp hz).resolve_left (pow_ne_zero 2 t)
  rw [pow_two,padicValInt.mul t t] at hu
  exact (padicValInt_dvd_iff (p:=5) ((d+1)/2) z).mpr (Or.inr (by omega))

theorem axis (lt : j < a) (u : null M a j x) : f ((j+1)/2) ∣ x.z := by
  apply half_power j
  have hu : f j ∣ x.z^2 + f a * x.z * x.k := ⟨M.q x.n,u.symm⟩
  apply (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (f_le lt.le) x.z) x.k)).mp hu

theorem min_exp (lt : j < a) (u : null M a j x) (v : null M a j y) :
    f j ∣ pairing M a j x y := by
  have g : f j ∣ x.z*y.z := dvd_trans (f_le (by omega : j ≤ (j+1)/2+(j+1)/2))
    (by rw [f_sum]; exact mul_dvd_mul (axis lt u) (axis lt v))
  unfold pairing read
  rw [mul_add, mul_left_comm x.z 2]
  have e := f_le lt.le
  exact dvd_sub (dvd_mul_right _ _) (dvd_add
    (dvd_add (dvd_mul_of_dvd_right g 2)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left e y.k) x.z))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e y.z) x.k))

end Routes

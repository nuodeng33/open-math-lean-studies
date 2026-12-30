import HyperReduce

/-! Inserting the spare isotropic direction changes the kernel, while preserving
the entire quadratic reading on arbitrary integer coefficients. -/

namespace HyperModel

variable {m : ℕ} {b : Fin m → Vec} {l : Fin m → Probe} {n : ℤ}

theorem quad_last (h : Valid b l) (t : ℤ) : quad (last b t) = 1 := by
  have hh : total b 19 = 0 := by simp [total,fun i => (h.1 i).2.2]
  rw [←h.2.1]
  simp [quad,last,hh]

theorem quad_evaluate (h : Valid b l) (t : ℤ) (a : Fin m → ℤ) (z : ℤ) :
    quad (evaluate b t a z) = quad (evaluate b 0 a z) := by
  simp [quad,collect,vanish19 h]

theorem closed (h : Valid b l) (a : Fin m → ℤ) (z : ℤ) :
    (∀ j, n ∣ evaluate b 0 a z j) ↔ ∀ i, n ∣ a i-z := by
  simp [criterion h]

theorem free (h : Valid b l) (a : Fin m → ℤ) (z : ℤ) :
    (∀ j, n ∣ evaluate b 1 a z j) ↔ (∀ i, n ∣ a i) ∧ n ∣ z := by
  simp only [criterion h,mul_one]
  exact ⟨fun u => ⟨fun i => (dvd_sub_left u.2).mp (u.1 i),u.2⟩,
    fun u => ⟨fun i => dvd_sub (u.1 i) u.2,u.2⟩⟩

theorem proper (h : Valid b l) (a : Fin m → ℤ) (z : ℤ)
    (missing : n ∣ z ∨ ∃ i, n ∣ a i) :
    (∀ j, n ∣ evaluate b 0 a z j) ↔ (∀ j, n ∣ evaluate b 1 a z j) := by
  rw [closed h,free h]
  constructor
  · intro ha
    have hz : n ∣ z := by
      rcases missing with e|⟨i,hi⟩
      · exact e
      · exact (dvd_sub_right hi).mp (ha i)
    exact ⟨fun i => (dvd_sub_left hz).mp (ha i),hz⟩
  · exact fun u i => dvd_sub (u.1 i) u.2

theorem full (h : Valid b l) (hne : ¬n ∣ 1) :
    (∀ j, n ∣ evaluate b 0 (fun _ => 1) 1 j) ∧
    ¬(∀ j, n ∣ evaluate b 1 (fun _ => 1) 1 j) := by
  simp [closed h,free h,hne]

end HyperModel

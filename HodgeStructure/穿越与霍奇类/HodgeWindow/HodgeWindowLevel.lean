import HodgeWindowCongruence

namespace HodgeWindow

variable {I : Type*} {T : Motion I}

theorem total_step (h : third T) {p : ℕ} (hp : Nat.Prime p)
    {x : Grid I} (hz : tally T p x = 0) : ∃ y : Grid I, x = (3 : ℕ) • y := by
  by_cases e : p = 3
  · subst p
    exact third_total h hz
  obtain ⟨u,hu⟩ := total_mod h p x
  rw [hz] at hu
  have h3 : ¬ 3 ∣ p := fun g => e ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp g).symm
  refine ⟨fun i => x i / 3, ?_⟩
  ext i
  have hi := congrFun hu i
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply] at hi ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hi ⊢
  have hh : ((p:ℤ) * x i) % 3 = 0 := by omega
  rw [Int.mul_emod] at hh
  have hc : (p:ℤ) % 3 = 1 ∨ (p:ℤ) % 3 = 2 := by omega
  rcases hc with hc|hc <;> rw [hc] at hh <;> omega

theorem tally_mul {n : ℕ} {x : Grid I}
    (hz : tally T n ((3 : ℕ) • x) = 0) : tally T n x = 0 := by
  rw [map_nsmul] at hz
  ext i
  have hi := congrFun hz i
  simp only [Pi.zero_apply, Pi.smul_apply] at hi ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hi
  omega

end HodgeWindow

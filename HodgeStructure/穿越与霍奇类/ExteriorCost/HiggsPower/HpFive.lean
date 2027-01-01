import HpSix

namespace HiggsPower

theorem five (n : ℕ) (hi : 6 ≤ n) : Hole (5*n) := by
  have dis : ∃ j : ℕ, (n+1=j ∨ j+1=n) ∧ j%5≠0 := by
    by_cases e : (n+1)%5=0
    · exact ⟨n-1,by omega⟩
    · exact ⟨n+1,by omega⟩
  obtain ⟨j,h,l⟩ := dis
  refine ⟨j,by omega,by omega,?_⟩
  rw [Nat.coprime_comm,Nat.coprime_mul_iff_left]
  refine ⟨small 5 j (by decide) (by decide) (by omega) (by omega) (by omega),?_⟩
  rcases h with rfl|rfl
  · rw [Nat.add_comm,Nat.coprime_add_self_right]
    simp
  · rw [Nat.add_comm,Nat.coprime_add_self_left]
    simp

theorem step (d j m : ℕ) (a : 1 ≤ m) (b : m ≤ 3)
    (c : m=2 → d%2≠0) (r : m=3 → d%3≠0)
    (h : d + m = 5*j ∨ 5*j + m = d) : Nat.Coprime j d := by
  have p : Nat.Coprime m d := small m d a (by omega) (by omega) (by omega) (by omega)
  apply Nat.Coprime.of_dvd (dvd_mul_left j 5) (dvd_refl d)
  rcases h with e|e
  · rw [← e,Nat.add_comm,Nat.coprime_add_self_left]
    exact p
  · rw [← e,Nat.add_comm,Nat.coprime_add_self_right,Nat.coprime_comm]
    rwa [← e,Nat.coprime_add_self_right] at p

end HiggsPower

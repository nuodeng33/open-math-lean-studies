import HpMod

namespace HiggsPower

def Hole (d : ℕ) : Prop := ∃ j : ℕ, d ≤ 6*j ∧ 4*j ≤ d ∧ Nat.Coprime j d

theorem six (n : ℕ) (hi : 8 ≤ n) : Hole (6*n) := by
  have alt : ∃ z : ℕ, 1 ≤ z ∧ z ≤ 4 ∧
      (z = 2 ∨ z = 4 → n % 2 ≠ 0) ∧ (z = 3 → n % 3 ≠ 0) ∧
      (n+z)%2 ≠ 0 ∧ (n+z)%3 ≠ 0 := by
    have h : n%6 = 0 ∨ n%6 = 1 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 ∨ n%6 = 5 := by omega
    rcases h with h|h|h|h|h|h
    · exact ⟨1,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩
  obtain ⟨z,hz,hz',p,q,r,s⟩ := alt
  refine ⟨n+z,by omega,by omega,?_⟩
  rw [Nat.coprime_comm,Nat.coprime_mul_iff_left,Nat.add_comm n z,
    Nat.coprime_add_self_right]
  exact ⟨small 6 _ (by decide) (by decide) (by omega) (by omega) (by omega),
     (small z n hz (by omega) (by omega) (by omega) (by omega)).symm⟩

end HiggsPower

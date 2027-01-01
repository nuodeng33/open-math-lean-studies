import HpSmall

namespace HiggsPower

def Visible (e i : ℕ) : Prop :=
  (∃ j : ℕ, 1 ≤ j ∧ j < 6*e ∧ i = 3*e+j) ∨
  (∃ j : ℕ, 1 ≤ j ∧ j < 4*e ∧ (i+j)%(12*e) = 2*e)

theorem arc (e i : ℕ) (he : 0 < e) (hi : i < 12*e) :
    Visible e i ↔ ¬(2*e ≤ i ∧ i ≤ 3*e) ∧ ¬(9*e ≤ i ∧ i ≤ 10*e) := by
  constructor
  · rintro (⟨j,u,v,w⟩|⟨j,u,v,w⟩)
    · omega
    by_cases k : i+j < 12*e
    · rw [Nat.mod_eq_of_lt k] at w
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at w
    omega
  · intro h
    by_cases a : i < 2*e
    · right
      refine ⟨2*e-i, by omega, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    by_cases b : i < 9*e
    · exact Or.inl ⟨i-3*e,by omega⟩
    right
    refine ⟨14*e-i, by omega, by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

end HiggsPower

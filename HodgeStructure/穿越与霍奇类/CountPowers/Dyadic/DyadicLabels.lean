import EvenRows

namespace DyadicBit

def same (m a b : ℕ) : Prop := a ≡ b [MOD m] ∨ a+b ≡ 0 [MOD m]

theorem halves {m : ℕ} (hm : 0 < m) (a : ℕ) :
    a%(2*m) = a%m ∨ a%(2*m) = a%m + m := by
  have h := Nat.mod_lt a (show 0 < 2*m by omega)
  have q := Nat.mod_mod_of_dvd a (Nat.dvd_mul_left m 2)
  by_cases ha : a%(2*m) < m
  · left
    rw [Nat.mod_eq_of_lt ha] at q
    exact q
  · rw [Nat.mod_eq_sub_mod (by omega : a%(2*m) ≥ m),
      Nat.mod_eq_of_lt (by omega : a%(2*m)-m < m)] at q
    omega

theorem liftEq {m a b : ℕ} (hm : 0 < m) (h : a ≡ b [MOD m]) :
    a ≡ b [MOD 2*m] ∨ a ≡ b+m [MOD 2*m] := by
  change a%m = b%m at h
  have q : (b+m) % m = b%m := Nat.add_mod_right b m
  have p := halves hm (b+m)
  have r := halves hm a
  have t := halves hm b
  have s : b%(2*m) ≠ (b+m)%(2*m) := by
    intro e
    have e' : b+0 ≡ b+m [MOD 2*m] := e
    have u : 0 ≡ m [MOD 2*m] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) e'
    have g := u.eq_of_lt_of_lt (by omega) (by omega)
    omega
  unfold Nat.ModEq
  omega

theorem lifted {m a b : ℕ} (hm : 0 < m) (h : same m a b) :
    same (2*m) a b ∨ same (2*m) a (b+m) := by
  rcases h with h | h
  · rcases liftEq hm h with e | e
    · exact Or.inl (Or.inl e)
    · exact Or.inr (Or.inl e)
  · rcases liftEq hm h with e | e
    · exact Or.inl (Or.inr e)
    · right
      right
      have h0 := e.add_right m
      rw [add_assoc,zero_add] at h0
      exact h0.trans (Nat.modEq_zero_iff_dvd.mpr (by rw [← Nat.two_mul]))

theorem transPair {m a b c : ℕ} (h₁ : same m a c) (h₂ : same m b c) : same m a b := by
  rcases h₁ with h | h <;> rcases h₂ with e | e
  · exact Or.inl (h.trans e.symm)
  · right
    rw [add_comm a b]
    exact (h.add_left b).trans e
  · exact Or.inr ((e.add_left a).trans h)
  · exact Or.inl (Nat.ModEq.add_right_cancel' c (h.trans e.symm))

theorem changeRight {m a b c : ℕ} (h : same m a b) (e : b ≡ c [MOD m]) :
    same m a c := by
  rcases h with h | h
  · exact Or.inl (h.trans e)
  · exact Or.inr ((e.symm.add_left a).trans h)

theorem phaseShift (r n : ℕ) :
    3^n + half r ≡ 3^(n+width r) [MOD size r] := by
  unfold Nat.ModEq
  rw [shiftPower,Nat.mod_add_mod]

theorem oddLabel (r a : ℕ) (ha : Odd a) :
    ∃ i < width r, same (half r) a (3^i) := by
  induction r with
  | zero =>
    have h := Nat.odd_iff.mp ha
    change ∃ i < 2, same 8 a (3^i)
    by_cases e : a%8 = 1 ∨ a%8 = 7
    · refine ⟨0,by decide,?_⟩
      change a%8 = 1 ∨ (a+1)%8 = 0
      omega
    · refine ⟨1,by decide,?_⟩
      change a%8 = 3 ∨ (a+3)%8 = 0
      omega
  | succ r ih =>
    obtain ⟨i,hi,h⟩ := ih
    rw [halfNext,next]
    rcases lifted (by unfold half;omega) h with l | l
    · exact ⟨i,by omega,l⟩
    · exact ⟨i+width r,by omega,changeRight l (phaseShift r i)⟩

theorem different {r a u : ℕ} (ha : Odd a) (hu : ¬same (half r) u 1) :
    ¬same (half r) (u*a) a := by
  have hc : (half r).Coprime a := by
    have h := (Nat.coprime_two_left.mpr ha).pow_left (r+1+2)
    rw [pow_add,pow_two] at h
    unfold half width
    rw [Nat.mul_comm 4]
    exact h
  intro h
  apply hu
  rcases h with e | e
  · left
    apply Nat.ModEq.cancel_right_of_coprime (c := a) hc
    rwa [one_mul]
  · right
    apply Nat.ModEq.cancel_right_of_coprime (c := a) hc
    rwa [add_mul,one_mul,zero_mul]

end DyadicBit

import PeriodIdeal

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}
variable {V : Type*} {Q : Form V} {u v : V}

theorem point (h0 : Q.norm u=0) (h : cost p a j q=a) :
    nullRow p a j q 0 (Q.norm u) 1 ∧
    ∀ g : ℕ, test Q p a j q 0 1 u g ↔ g ∣ p^cost p a j q := by
  have hn : nullRow p a j q 0 (Q.norm u) 1 := by simp [nullRow,h0]
  refine ⟨hn,fun g => ⟨fun f => ?_,fun f => ?_⟩⟩
  · rw [h]
    have e : (g:ℤ) ∣ (p:ℤ)^a := by simpa using f.1
    exact_mod_cast e
  · obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp f
    have ll := lower hn
    have hh := pow_dvd_pow (p:ℤ) hi
    exact test_power.mpr ⟨dvd_trans hh ll.1,fun v => dvd_trans hh (ll.2.1 v),
      dvd_trans hh ll.2.2⟩

theorem minimum (b : basis Q p) (h0 : ∃ v, Q.norm v=0) (a j : ℕ) (q : ℤ) :
    (∀ z u k, nullRow p a j q z (Q.norm u) k →
          test Q p a j q z k u (p^cost p a j q)) ∧
    ∃ z u k, nullRow p a j q z (Q.norm u) k ∧
       ∀ g : ℕ, test Q p a j q z k u g ↔ g ∣ p^cost p a j q := by
  refine ⟨fun _ _ _ h => all_readings h,?_⟩
  rcases (profile p a j q).1.eq_or_lt with h|h
  · obtain ⟨v,hv⟩ := h0
    exact ⟨0,v,1,point hv h⟩
  · exact ⟨_,classify b h⟩

end Period

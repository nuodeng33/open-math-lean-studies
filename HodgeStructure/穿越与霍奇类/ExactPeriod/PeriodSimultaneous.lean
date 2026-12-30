import PeriodMinimum

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}
variable {V : Type*} {Q : Form V} {u v : V}

theorem primary (b : basis Q p) (d : cost p a j q < a) :
    ∃ u v k, nullRow p a j q ((p:ℤ)^gap p j q) (Q.norm u) k ∧
      ¬ (p:ℤ) ∣ Q.pair u v ∧
      ∀ g : ℕ, test Q p a j q ((p:ℤ)^gap p j q) k u g ↔ g ∣ p^cost p a j q := by
  obtain ⟨u,v,k,h,t⟩ := seed b a j q
  refine ⟨u,v,k,h,unit_pair t,fun g => ⟨fun f => ?_,fun f => ?_⟩⟩
  · have ha := f.2.2
    rw [←pow_add] at ha
    have hnat : g ∣ p^(a+gap p j q) := by exact_mod_cast ha
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hnat
    exact pow_dvd_pow _ (sharp d (upper t (test_power.mp f)))
  · obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp f
    have t' := pow_dvd_pow (p:ℤ) hi
    have s := lower h
    exact test_power.mpr ⟨dvd_trans t' s.1,fun w => dvd_trans t' (s.2.1 w),
      dvd_trans t' s.2.2⟩

theorem same_row (b : basis Q p) (d : cost p a j q < a) :
    ∃ z u k, nullRow p a j q z (Q.norm u) k ∧
      (∀ g : ℕ, test Q p a j q z k u g ↔ g ∣ p^cost p a j q) ∧
      ∀ t v r, nullRow p a j q t (Q.norm v) r → (p:ℤ)^a*z ∣ (p:ℤ)^a*t := by
  obtain ⟨u,v,k,h,_,e⟩ := primary b d
  refine ⟨_,u,k,h,e,fun _ _ _ r => ?_⟩
  rw [←pow_add]
  exact denominator r d

end Period

import PeriodChoice

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}
variable {V : Type*} {Q : Form V} {u v : V}


def test (Q : Form V) (p a j : ℕ) (q z k : ℤ) (u : V) (g : ℕ) : Prop :=
  (g:ℤ) ∣ 2*q*z-(p:ℤ)^a*k ∧
  (∀ v, (g:ℤ) ∣ (p:ℤ)^j*Q.pair u v) ∧
  (g:ℤ) ∣ (p:ℤ)^a*z

omit hp in
theorem test_power {i : ℕ} :
    test Q p a j q z k u (p^i) ↔ pairing Q p a j q z k u i := by
  unfold test pairing
  rw [Nat.cast_pow]

theorem all_readings (h : nullRow p a j q z (Q.norm u) k) :
    test Q p a j q z k u (p^cost p a j q) := test_power.mpr (lower h)

theorem classify (b : basis Q p) (d : cost p a j q < a) :
    ∃ u k, nullRow p a j q ((p:ℤ)^gap p j q) (Q.norm u) k ∧
       ∀ g : ℕ, test Q p a j q ((p:ℤ)^gap p j q) k u g ↔ g ∣ p^cost p a j q := by
  obtain ⟨u,k,h,e⟩ := attains b d
  refine ⟨u,k,h,fun g => ⟨fun f => ?_,fun f => ?_⟩⟩
  · have ha := f.2.2
    rw [←pow_add] at ha
    have hnat : g ∣ p^(a+gap p j q) := by exact_mod_cast ha
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hnat
    exact pow_dvd_pow _ ((e i).mp (test_power.mp f))
  · obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp f
    exact test_power.mpr ((e i).mpr hi)

end Period

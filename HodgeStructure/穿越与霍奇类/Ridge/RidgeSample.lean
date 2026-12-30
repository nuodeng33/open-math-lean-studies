import RidgeGrid

namespace Ridge
open Finset Polynomial

variable {p : ℤ} {g : ℕ → ℚ} {n : ℕ}

theorem extract (hp : Prime p) (hs : scaled p g n)
    (P : ℚ[X]) (hd : P.natDegree ≤ n)
    (h : ∀ i ∈ range (n+1), ∃ y : ℤ, P.eval (g i) = y) :
    valid p ((n.factorial:ℚ) * P.coeff n) := by
  have e : P.degree < #(range (n+1)) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hd)
  have t := Lagrange.coeff_eq_sum (distinct hs) e
  rw [card_range,Nat.add_sub_cancel] at t
  rw [t,mul_sum]
  apply valid_sum hp
  intro i hi
  obtain ⟨y,hy⟩ := h i hi
  rw [hy]
  exact contribution hp hs i hi y

theorem visible {m v q : ℤ} (hm : p ∣ m) (hv : ¬ p ∣ v) (n : ℕ) :
    scaled p (fun i => (perm v (m*q) i : ℚ)) n := by
  intro i _ j _ _
  refine ⟨v+m*(q*(i+j)),transfer_unit hv (dvd_mul_of_dvd_left hm _),?_⟩
  unfold perm ticks
  push_cast
  ring

theorem remove {p M r : ℕ} (hp : p.Prime) (k : ℕ) (hM : p^k ∣ M) (a : ℚ)
    (hr : (M:ℚ)*a = r) (ha : valid p a) : p^k ∣ r := by
  obtain ⟨d,z,hd,hz⟩ := ha
  have e : (d:ℚ)*r = M*(z:ℚ) := by rw [←hr,mul_left_comm, hz]
  have t : d*(r:ℤ) = M*z := by exact_mod_cast e
  have s : (p:ℤ)^k ∣ (M:ℤ) := by exact_mod_cast hM
  have h' := dvd_mul_of_dvd_left s z
  rw [←t] at h'
  have h := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left k hd h'
  exact_mod_cast h

theorem samples {m r : ℕ} (P : ℚ[X]) (hd : P.natDegree ≤ n)
    (lead : (m^n:ℕ)*(n.factorial * P.coeff n) = (r:ℚ))
    (tests : ∀ p : ℕ, p.Prime → p ∣ m → ∃ v q : ℤ, ¬(p:ℤ) ∣ v ∧
      ∀ i ∈ range (n+1), ∃ y : ℤ, P.eval (perm v (m*q) i : ℚ) = y) : m^n ∣ r := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have hm := hp.dvd_of_dvd_pow ((dvd_pow_self _ k.succ_ne_zero).trans hk)
    obtain ⟨v,q,hv,t⟩ := tests p hp hm
    have h' : (p:ℤ) ∣ (m:ℤ) := by exact_mod_cast hm
    exact remove hp _ hk _ lead (extract (Nat.prime_iff_prime_int.mp hp)
      (visible (q:=q) h' hv n) P hd t)

end Ridge

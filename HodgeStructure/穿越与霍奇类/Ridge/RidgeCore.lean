import RidgeTogether

namespace Ridge
open Polynomial Finset

variable {v : ℤ} {m : ℕ}

theorem sieve (hv : regular m v) {r n : ℕ} (hm : m ≠ 0)
    {a : ℚ} (he : (m^n:ℕ)*a = (r:ℚ)) :
    (∃ z : ℤ, (v:ℚ)*a = z) ↔ m^n ∣ r := by
  constructor
  · rintro ⟨z,hz⟩
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    cases k with
    | zero => simp
    | succ k =>
      have d := hp.dvd_of_dvd_pow ((dvd_pow_self _ k.succ_ne_zero).trans hk)
      exact remove hp _ hk _ he ⟨v,z,hv p hp d,hz⟩
  · rintro ⟨k,hk⟩
    have hm' : ((m^n:ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hm)
    rw [hk,Nat.cast_mul] at he
    have t := mul_left_cancel₀ hm' he
    refine ⟨v*k,?_⟩
    rw [Int.cast_mul,Int.cast_natCast,t]

theorem one_test (q : ℤ) (n : ℕ) (hm : 1 < m) (hv : regular m v) :
    ∃ w : ℕ → ℤ, ∀ (r : ℕ) (P : ℚ[X]), P.natDegree ≤ n →
      (m^n:ℕ)*(n.factorial * P.coeff n) = (r:ℚ) →
      ((∃ z : ℤ, (∑ i ∈ range (n+1), (w i:ℚ)*P.eval (test v q m i)) = z) ↔
        honestShape n m r) := by
  obtain ⟨U,hu,w,hw⟩ := combine q n hm hv
  refine ⟨w,?_⟩
  intro r P hd he
  rw [←hw P hd,mul_assoc,all_values]
  exact sieve hu (by omega) he

theorem fewer_fail {n : ℕ} (hm : 1 < m) (hn : n ≠ 0)
    (u : ℕ → ℚ) :
    ∃ P : ℚ[X], P.natDegree ≤ n ∧ (m^n:ℕ)*(n.factorial * P.coeff n) = (1:ℚ) ∧
      (∀ i ∈ range n, P.eval (u i) = 0) ∧ ¬ honestShape n m 1 := by
  obtain ⟨P,hp,he,hv⟩ := conceal (m:=m) (by omega) n u
  refine ⟨P,hp,he,hv,?_⟩
  rw [all_values]
  intro h
  have z := Nat.eq_one_of_dvd_one ((dvd_pow_self _ hn).trans h)
  omega

end Ridge

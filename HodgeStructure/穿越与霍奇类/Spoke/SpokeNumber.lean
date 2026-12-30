import SpokePower

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {I : Ideal R} {p a b n : ℕ}

theorem int_gcd (ha : (a:R) ∈ I) (hb : (b:R) ∈ I) :
    (Nat.gcd a b:R) ∈ I := by
  have h := congrArg (Int.castRingHom R) (Nat.gcd_eq_gcd_ab a b)
  simp only [map_add,map_mul,Int.coe_castRingHom,Int.cast_natCast] at h
  rw [h]
  exact I.add_mem (Ideal.mul_mem_right _ I ha) (Ideal.mul_mem_right _ I hb)

theorem scalar_order (hp : p.Prime) (hi : (p:R)^(n+1) ∈ I) (hl : (p:R)^n ∉ I)
    (m : ℕ) : (m:R) ∈ I ↔ p^(n+1) ∣ m := by
  rw [← Nat.cast_pow] at hi
  constructor
  · intro ha
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right m (p^(n+1)))
    by_cases h : k = n+1
    · rw [h] at he
      exact Nat.gcd_eq_right_iff_dvd.mp he
    exfalso
    apply hl
    have hg := int_gcd ha hi
    rw [he,Nat.cast_pow] at hg
    exact I.mem_of_dvd (pow_dvd_pow _ (show k ≤ n by omega)) hg
  · rintro ⟨b,rfl⟩
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hi

theorem box_order (hp : p.Prime) {q i j : ℕ} (hq : 0 < q) (hu : ¬ p ∣ (i+j).choose i)
    (m : ℕ) : (m:ℤ[X]) ∈ box p q i j ↔ p^(i+j+1) ∣ m := by
  obtain ⟨h1,h2⟩ := exact_order hp hq hu
  exact scalar_order hp h1 h2 m

end
end LocalArity

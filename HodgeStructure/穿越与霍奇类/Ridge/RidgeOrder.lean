import RidgeRead
import Mathlib.Data.Nat.Factorization.Basic

namespace Ridge
variable {V : Type*}
variable {p n N r D : ℕ} {Q : Quad V}

theorem strip (hp : Prime (p : ℤ)) {a b c : ℤ} (ha : ¬(p : ℤ) ∣ a)
    (hc : ¬(p : ℤ) ∣ c) (e k : ℕ)
    (h : (p : ℤ)^(e+k) ∣ ((p : ℤ)^e*a)*b*c^n) : (p : ℤ)^k ∣ b := by
  rw [pow_add, mul_assoc, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h
  have hn : ¬ (p : ℤ) ∣ c^n := fun h' => hc (hp.dvd_of_dvd_pow h')
  exact hp.pow_dvd_of_dvd_mul_right _ hn (hp.pow_dvd_of_dvd_mul_left _ ha h)

theorem at_prime (C : Data Q n N r D) (hp : p.Prime) (init : seed Q p)
    (k : ℕ) (hN : p^k ∣ N) : p^k ∣ r := by
  obtain ⟨e,d,hd,hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd C.hD p hp.ne_one
  have prime := Nat.prime_iff_prime_int.mp hp
  obtain ⟨x,w,_,_,hl,hq⟩ := develop Q prime init (e+k)
  obtain ⟨a,b,h⟩ := relation C x
  have hD' : (D:ℤ) = (p:ℤ)^e*d := by exact_mod_cast hD
  have hm : (p:ℤ)^k ∣ (N:ℤ) := by exact_mod_cast hN
  have hn : ¬(p:ℤ) ∣ (d:ℤ) := by exact_mod_cast hd
  have hg : (p:ℤ)^(e+k) ∣ (D:ℤ)*N*a := by
    rw [pow_add,hD']
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_right _ _) hm) _
  have hh := dvd_sub hg (dvd_mul_of_dvd_left hq b)
  rw [h,add_sub_cancel_right,hD'] at hh
  have h' := strip prime hn hl e k hh
  exact_mod_cast h'

theorem denominator (C : Data Q n N r D)
    (start : ∀ p : ℕ, p.Prime → p ∣ N → seed Q p) : N ∣ r := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    exact at_prime C hp (start p hp ((dvd_pow_self _ k.succ_ne_zero).trans hk)) _ hk

end Ridge

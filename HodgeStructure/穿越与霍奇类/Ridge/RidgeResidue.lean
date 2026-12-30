import RidgeCost
import Mathlib.Data.ZMod.Basic

namespace Ridge
variable {p : ℕ}

def perm (a b : ℤ) (x : ℤ) : ℤ := a*x + b*x^2

theorem injective_mod {a b : ℤ} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a)
    (hb : (p:ℤ) ∣ b) (k : ℕ) {x y : ℤ} (h : (p:ℤ)^k ∣ perm a b x - perm a b y) :
    (p:ℤ)^k ∣ x-y := by
  have he : perm a b x - perm a b y = (a+b*(x+y))*(x-y) := by
    unfold perm
    ring
  rw [he] at h
  have hd := transfer_unit ha (dvd_mul_of_dvd_left hb (x+y))
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left k hd h

theorem surjective_mod {a b : ℤ} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a)
    (hb : (p:ℤ) ∣ b) (k : ℕ) (w : ℤ) :
    ∃ x : ℕ, (p:ℤ)^k ∣ perm a b x - w := by
  have : NeZero (p^k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let g : ZMod (p^k) → ZMod (p^k) := fun x => (perm a b x.val : ZMod (p^k))
  have h : Function.Injective g := by
    intro x y hxy
    have he : (p:ℤ)^k ∣ perm a b x.val - perm a b y.val := by
      rw [←Int.natCast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
      exact sub_eq_zero.mpr hxy
    have hd := injective_mod hp ha hb k he
    rw [←Int.natCast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at hd
    exact sub_eq_zero.mp hd
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective h w
  refine ⟨x.val,?_⟩
  rw [←Int.natCast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
  exact sub_eq_zero.mpr hx

end Ridge

import KSFinalQjRead

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

theorem nil_power {x : R} (hx : IsNilpotent x) {n : ℕ} (hn : 0 < n) :
    IsNilpotent (x^n) := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k,by rw [← pow_mul, mul_comm,pow_mul,hk,zero_pow hn.ne']⟩

theorem nil_cubic {x : R} (hx : IsNilpotent x) (h : x + x ^ 3 = 0) :
    x = 0 := by
  have hu := (nil_power hx (by decide : 0 < 2)).isUnit_one_add
  exact hu.mul_left_eq_zero.1 (show x * (1 + x ^ 2) = 0 from
    (show x * (1 + x ^ 2) = x + x ^ 3 by ring).trans h)

theorem nil_pair {x y : R} (hx : IsNilpotent x)
    (h : x + y ^ 3 = 0) (g : x ^ 3 + y = 0) : x = 0 ∧ y = 0 := by
  have hy : y = -(x^3) := eq_neg_of_add_eq_zero_right g
  subst y
  have hu := (nil_power hx (by decide : 0 < 8)).isUnit_one_sub
  have h0 : x * (1 - x ^ 8) = 0 :=
    (show x * (1 - x ^ 8) = x + (-x ^ 3) ^ 3 by ring).trans h
  have hz := hu.mul_left_eq_zero.1 h0
  simp [hz]

end QuarticJet
end
end KSFinal

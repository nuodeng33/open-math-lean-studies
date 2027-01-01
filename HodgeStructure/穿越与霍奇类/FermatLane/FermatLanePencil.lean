import FermatLaneEleven

namespace FermatLane

variable {R : Type*} [CommRing R]

theorem check_fibre (t : R) : p11 0 0 1 t = 11+11*t^2 := by
  rw [newton]
  simp [co0, co1, co2]
  ring

def disc (a b c : R) := co1 a b c ^ 2 - 4 * co2 a b c * co0 a b c

theorem witness_pair :
    co2 (0 : ℤ) 0 1 = 11 ∧ disc (0 : ℤ) 0 1 = -484 := by
  decide +kernel

theorem singular_zero {K : Type*} [Field K] [CharZero K] {a b c x y z : K}
    (hd : disc a b c ≠ 0)
    (h1 : 2*co2 a b c*x + co1 a b c*z = 0)
    (h2 : 2*y = 0) (h3 : co1 a b c*x + 2*co0 a b c*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : disc a b c * x = 0 := by
    unfold disc
    linear_combination co1 a b c * h3 - 2*co0 a b c * h1
  have hz : disc a b c * z = 0 := by
    unfold disc
    linear_combination co1 a b c * h1 - 2*co2 a b c * h3
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd, (mul_eq_zero.mp h2).resolve_left two_ne_zero,
    (mul_eq_zero.mp hz).resolve_left hd⟩

end FermatLane

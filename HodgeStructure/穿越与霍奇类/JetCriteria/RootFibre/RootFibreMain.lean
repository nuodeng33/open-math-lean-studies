import RootFibreTwice

namespace RootFibre

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem turnA {t : K} (a l : K) (m : ℕ) (ht : t ≠ 0) :
    twistD t⁻¹ l * (a / (t ^ m) ^ 2) = twistD t l * a / (t ^ (m+2)) ^ 2 := by
  rw [turnD l ht, (turnScale (t:=t) m).1]
  field_simp

theorem turnB {t : K} (a c l : K) (m : ℕ) (ht : t ≠ 0) :
    twistD t⁻¹ l ^ 2 * splitB (a / (t ^ m)^2) (-c / (t ^ m)^4) =
      splitB (twistD t l * a / (t ^ (m+2)) ^ 2)
        (-(twistD t l ^ 2 * c) / (t ^ (m+2)) ^ 4) := by
  rw [turnD l ht, (turnScale (t:=t) m).1, (turnScale (t:=t) m).2]
  unfold splitB
  field_simp

theorem quartic_twist {i t a c x y : K} (l : K) (m : ℕ)
    (hi : i ^ 2 = -(1/2 : K)) (ht : t ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : On (twistD t l * a) (twistD t l ^ 2 * splitB a c) x y) :
    Twice i (t ^ (m+2)) (twistD t l * a) (twistD t l ^ 2 * splitB a c)
      (twistD t⁻¹ l * (a / (t ^ m) ^ 2))
      (twistD t⁻¹ l ^ 2 * splitB (a / (t ^ m)^2) (-c / (t ^ m)^4)) x y := by
  have aux : twistD t l ^ 2 * splitB a c = splitB (twistD t l * a) (twistD t l ^ 2 * c) :=
    by unfold splitB; ring
  rw [aux] at h ⊢
  rw [turnA a l m ht, turnB a c l m ht]
  exact twice_of_turn hi (pow_ne_zero _ ht) hx hy h

end RootFibre

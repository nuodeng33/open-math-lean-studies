import RootFibreSecond

namespace RootFibre

variable {K : Type*} [Field K] [CharZero K]

def splitB (a c : K) := a ^ 2 / 8 + c

def twistD (t l : K) := t * (t ^ 2 - l * t + 1)

theorem coefficients {i z : K} (a c : K) (hi : i ^ 2 = -(1/2 : K)) (hz : z ≠ 0) :
    a / z ^ 2 = da (i / z) a ∧
    splitB (a / z ^ 2) (-c / z ^ 4) = db (i / z) a (splitB a c) := by
  constructor
  · unfold da
    rw [div_pow, hi]
    field_simp
  · unfold splitB db
    rw [show (i / z) ^ 4 = ((i / z) ^ 2) ^ 2 by ring, div_pow i z 2, hi]
    field_simp
    ring

theorem scales {i z : K} (hi : i ^ 2 = -(1/2 : K)) (hz : z ≠ 0) :
    i / z ≠ 0 ∧ i / z * (i * z) = -(1/2 : K) := by
  have hmul : i / z * (i * z) = -(1/2 : K) := by
    rw [← hi]
    field_simp
  refine ⟨?_, hmul⟩
  intro e
  rw [e, zero_mul] at hmul
  exact (neg_ne_zero.mpr (div_ne_zero one_ne_zero (by norm_num : (2 : K) ≠ 0))) hmul.symm

omit [CharZero K] in
theorem turnD {t : K} (l : K) (ht : t ≠ 0) :
    twistD t⁻¹ l = twistD t l / t ^ 4 := by
  unfold twistD
  field_simp
  ring

omit [CharZero K] in
theorem turnScale {t : K} (m : ℕ) :
    (t ^ (m + 2)) ^ 2 = t ^ 4 * (t ^ m) ^ 2 ∧
    (t ^ (m + 2)) ^ 4 = (t ^ 4) ^ 2 * (t ^ m) ^ 4 := by
  rw [pow_add]
  constructor <;> ring

end RootFibre

import ShortSpanKernel

namespace ShortSpan

open Module

variable {I J : Type*} [Fintype I] [Fintype J] {A : J → I → ℤ} {N h : ℕ}

theorem count_gap (ha : ∀ j, limited h (A j)) :
    (N + 1) ^ gap A N ≤ (2 * Fintype.card I * h + 1) ^ finrank ℚ (rows A) := by
  let m := finrank ℚ (rows A)
  let r := finrank ℚ (short A N)
  let B := 2 * Fintype.card I * h + 1
  have hd : Fintype.card I = gap A N + (m + r) := by
    have := rank_balance A
    have := smaller A N
    unfold gap m r
    omega
  have he : 2 * (Fintype.card I * h * N) + 1 ≤ B * (N+1) := by
    unfold B
    nlinarith only [Nat.zero_le (2 * Fintype.card I * h), Nat.zero_le N]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < N + 1 by omega) (m + r))
  calc
    _ = (N+1) ^ Fintype.card I := by rw [← pow_add, ← hd]
    _ ≤ _ := box_bound ha
    _ ≤ (B * (N+1)) ^ m * (N+1)^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he m)
    _ = _ := by rw [mul_pow, mul_assoc, ← pow_add]

theorem small_gap {D r : ℕ} (ha : ∀ j, limited h (A j))
    (hd : 0 < D) (hsize : Fintype.card I ≤ r * D)
    (hc : (2 * Fintype.card I * h + 1)^r ≤ N) :
    gap A N < D := by
  by_contra! he
  have hh := rank_balance A
  have ht : finrank ℚ (rows A) ≤ r * D := by omega
  have hq : (N+1)^D ≤ (2 * Fintype.card I * h + 1) ^ (r*D) := by
    apply le_trans (Nat.pow_le_pow_right (by omega : 0 < N+1) he)
    exact (count_gap ha).trans (Nat.pow_le_pow_right (by omega) ht)
  rw [pow_mul] at hq
  exact (not_lt.mpr hq) (Nat.pow_lt_pow_left (by omega) hd.ne')

end ShortSpan

import SevenData

open Matrix

namespace KSSeven

variable {R : Type} [CommRing R] {A B C : Matrix J J R}

theorem keeps_mul (a : keeps A) (b : keeps B) : keeps (A*B) := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k.val 7 with hk|hk
  · rw [b k j hk hj, mul_zero]
  · rw [a i k hi hk, zero_mul]

theorem keeps_power (a : keeps A) (m : ℕ) : keeps (A^m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    intro i j hi hj
    have h : i ≠ j := by intro e; subst j; omega
    exact one_apply_ne h
  | succ m ih =>
    rw [pow_succ]
    exact keeps_mul ih a

theorem cross_trace (h : crosses A) (b : keeps B) : (A*B).trace = 0 := by
  rw [trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : i.val < 7
  · rw [h i k (.inl hi), zero_mul]
  rcases lt_or_ge k.val 7 with hk|hk
  · rw [b k i hk (by omega), mul_zero]
  · rw [h i k (.inr hk), zero_mul]

theorem cyclic_zero (h : crosses (B*A - A*B)) (c : keeps C) :
    (B*(C*A - A*C)).trace = 0 := by
  have hv := cross_trace h c
  rw [sub_mul, trace_sub,mul_assoc B A C] at hv
  rw [mul_sub,trace_sub]
  have h1 := Matrix.trace_mul_cycle B C A
  rw [mul_assoc] at h1
  rw [h1]
  exact sub_eq_zero.mpr (sub_eq_zero.mp hv).symm

theorem graded_zero (h : crosses (B*A - A*B)) (a : keeps A)
    (c : keeps C) (e : C*A - A*C = A) (k : ℕ) :
    (B*A^(k+1)).trace = 0 := by
  have eq : C*A^k*A - A*(C*A^k) = A^(k+1) := by
    calc
      _ = (C*A - A*C)*A^k := by
        rw [sub_mul, mul_assoc C, mul_assoc C, mul_assoc A, ← pow_succ, ← pow_succ']
      _ = _ := by rw [e,pow_succ']
  have hp := cyclic_zero h (keeps_mul c (keeps_power a k))
  rwa [eq] at hp

end KSSeven
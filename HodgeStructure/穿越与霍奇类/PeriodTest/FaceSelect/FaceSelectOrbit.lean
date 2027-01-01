import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The growth comparison in the null-cone argument, over natural numbers. -/

namespace FaceSelect

theorem binomial_step (p q d : ℕ) :
    d * q.choose p + q.choose (p + 1) ≤ (q + d).choose (p + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.succ_mul,
      add_comm (d * _), add_assoc]
    exact Nat.add_le_add (Nat.choose_le_choose p (Nat.le_add_right ..)) ih

theorem lower (p k d : ℕ) :
    d * (k + 1) ^ p ≤ p.factorial *
      ((k + d + p + 1).choose (p + 1) - (k + p + 1).choose (p + 1)) := by
  have hs : d * (k + p + 1).choose p ≤
      (k + d + p + 1).choose (p + 1) - (k + p + 1).choose (p + 1) := by
    have h := binomial_step p (k + p + 1) d
    rw [show k + p + 1 + d = k + d + p + 1 by omega] at h
    omega
  have hp : (k + 1)^p ≤ p.factorial * (k + p + 1).choose p := by
    have h := Nat.pow_succ_le_ascFactorial (k + 1) p
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  exact (Nat.mul_le_mul_left d hp).trans
    ((le_of_eq (mul_left_comm ..)).trans (Nat.mul_le_mul_left _ hs))

theorem elementary (x d p : ℕ) :
    (x + d)^p * (x + d) ≤ x^p * (x + d) + (x + d)^p * (p * d) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := Nat.mul_le_mul_right (x + d) ih
    have h' := Nat.mul_le_mul_right ((x + d) * d)
      (Nat.pow_le_pow_left (Nat.le_add_right x d) p)
    rw [pow_succ, pow_succ]
    linarith only [h,h']

theorem leading (d p A : ℕ)
    (h : ∀ k : ℕ, d * (k + 1)^p ≤ A * (k + 1 + d)^p) : d ≤ A := by
  by_contra hlt
  let k := d * (p * d)
  let u := k + 1 + d
  have hu : 0 < u := by unfold u; omega
  have hgap : d * (p * d) + A * u < d * u := by
    have hstep : A + 1 ≤ d := by omega
    have hku : d * (p * d) < u := by unfold u k; omega
    have hmul := Nat.mul_le_mul_right u hstep
    linarith only [hku, hmul]
  have hpow := Nat.mul_lt_mul_of_pos_right hgap (Nat.pow_pos (n := p) hu)
  have h1 : u^p * u ≤ (k + 1)^p * u + u^p * (p * d) := elementary _ _ _
  have h2 : d * (k + 1)^p ≤ A * u^p := h k
  linarith only [hpow, Nat.mul_le_mul_left d h1, Nat.mul_le_mul_right u h2]

end FaceSelect

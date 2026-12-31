import DegreeArrow
import Mathlib.Tactic.Ring

/-! Input bounds are the partial-degree estimate and the two surface inequalities.
No smoothness or intersection theorem is encoded in this file. -/
namespace DegreeResidual
open Polynomial

theorem container {k : Type*} [Field k] {r d δ s b e : ℕ}
    (A : Matrix (Fin (r+1)) (Fin (r+1)) k[X])
    (col : ∀ i, (A i 0).coeff 0 = 0)
    (rest : ∀ i (j : Fin r), (A i j.succ).coeff 0 = if i = j.succ then 1 else 0)
    (signal : (A 0 0).coeff 1 ≠ 0)
    (bound : ∀ i j, (A i j).natDegree ≤ δ)
    (vanish : (r+1)*δ < d → A.det.coeff 1 = 0)
    (bezout : s * δ ≤ b * e) :
    s*d ≤ ((r+1)*b)*e := by
  have h := (DegreeArrow.threshold A col rest signal bound vanish).2.2
  calc
    s*d ≤ s*((r+1)*δ) := Nat.mul_le_mul_left _ h
    _ = (r+1)*(s*δ) := by ring
    _ ≤ (r+1)*(b*e) := Nat.mul_le_mul_left _ bezout
    _ = ((r+1)*b)*e := by ring

theorem square {s d e C : ℕ} (he : 0 < e) (h : s*d ≤ C*e)
    (small : C^2 * e < d^2) : s^2 < e := by
  apply Nat.lt_of_mul_lt_mul_right (a := d^2)
  calc
    s^2*d^2 = (s*d)*(s*d) := by ring
    _ ≤ (C*e)*(C*e) := Nat.mul_le_mul h h
    _ = e * (C^2 * e) := by ring
    _ < e * d^2 := Nat.mul_lt_mul_of_pos_left small he

theorem budget {s d e C p : ℕ} (h : s*d ≤ C*e)
    (small : 2*(p+3)*C*e < d^2) :
    2*(p+3)*s < d := by
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  calc
    2*(p+3)*s*d = 2*(p+3)*(s*d) := by ring
    _ ≤ 2*(p+3)*(C*e) := Nat.mul_le_mul_left _ h
    _ = 2*(p+3)*C*e := by ring
    _ < d^2 := small
    _ = d*d := by ring

theorem eliminate {s d e t : ℕ} (hlarge : s^2 < e)
    (hr : t+e ≤ s*d)
    (hindex : (s*(d+1-s))*t ≤ t^2) : t = 0 := by
  by_contra hh
  have ded : s*(d+1-s) ≤ t :=
    Nat.le_of_mul_le_mul_right (by simpa [pow_two] using hindex) (Nat.pos_of_ne_zero hh)
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one, ←sq] at ded
  omega

theorem surface {k : Type*} [Field k] {r d δ s b e p t : ℕ}
    (A : Matrix (Fin (r+1)) (Fin (r+1)) k[X])
    (col : ∀ i, (A i 0).coeff 0 = 0)
    (rest : ∀ i (j : Fin r), (A i j.succ).coeff 0 = if i = j.succ then 1 else 0)
    (signal : (A 0 0).coeff 1 ≠ 0)
    (bound : ∀ i j, (A i j).natDegree ≤ δ)
    (vanish : (r+1)*δ < d → A.det.coeff 1 = 0)
    (bezout : s * δ ≤ b * e)
    (he : 0 < e)
    (smallA : ((r+1)*b)^2 * e < d^2)
    (smallB : 2*(p+3)*((r+1)*b)*e < d^2)
    (hr : t+e ≤ s*d)
    (hindex : (s*(d+1-s))*t ≤ t^2) :
    s^2 < e ∧ 2*(p+3)*s < d ∧ t = 0 := by
  have h := container A col rest signal bound vanish bezout
  have q := square he h smallA
  exact ⟨q,budget h smallB, eliminate q hr hindex⟩

end DegreeResidual

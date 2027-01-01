import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel

namespace NodeCompare

variable {A : Type} [Ring A]

def firstDiff (x y : A) : ℕ → A
  | 0 => 0
  | a+1 => x * firstDiff x y a + y^a

def secondDiff (x y z : A) : ℕ → A
  | 0 => 0
  | a+1 => firstDiff x y a + z * secondDiff x y z a

theorem power_rule {x y : A} (h : Commute x y) (a : ℕ) :
    (x-y) * firstDiff x y a = x^a - y^a := by
  induction a with
  | zero => simp [firstDiff]
  | succ a ih =>
    have he : (x-y) * x = x * (x-y) := by rw [sub_mul, mul_sub, h.eq]
    rw [firstDiff, mul_add, ← mul_assoc, he, mul_assoc, ih,
      mul_sub, sub_mul, pow_succ' x, pow_succ' y]
    abel

theorem split_diff {x y z : A} (h : Commute x z) (a : ℕ) :
    (x-z) * secondDiff x y z a = firstDiff x y a - firstDiff z y a := by
  induction a with
  | zero => simp [firstDiff, secondDiff]
  | succ a ih =>
    have he : (x-z) * z = z * (x-z) := by rw [sub_mul, mul_sub, h.eq]
    rw [secondDiff, mul_add, ← mul_assoc (x-z) z, he, mul_assoc z (x-z), ih,
      mul_sub, sub_mul, firstDiff, firstDiff]
    abel

theorem scaled_diff {s y : A} (h : Commute s y) (a : ℕ) :
    firstDiff (s*y) y (a+1) = y^a * firstDiff s 1 (a+1) := by
  induction a with
  | zero => simp [firstDiff]
  | succ a ih =>
    rw [firstDiff, ih, ← mul_assoc, mul_assoc s y, ← pow_succ' y,
        (h.pow_right (a+1)).eq, firstDiff.eq_2 s 1 (a+1), one_pow, mul_add, mul_one, mul_assoc]

theorem vanishing {s : A} {a : ℕ} (hs : s^a = 1) (hu : IsUnit (s-1)) :
    firstDiff s 1 a = 0 := by
  have ht := power_rule (Commute.one_right s) a
  apply hu.mul_right_inj.mp
  rw [ht, one_pow, hs, sub_self, mul_zero]

theorem factor {x y s : A} (a : ℕ) (h : Commute x y) (hx : Commute x s)
    (hy : Commute s y) (hs : s^(a+2) = 1) (hu : IsUnit (s-1)) :
    (x-y) * (x-s*y) * secondDiff x y (s*y) (a+2) = x^(a+2)-y^(a+2) := by
  rw [mul_assoc, split_diff (hx.mul_right h), scaled_diff hy (a+1),
    vanishing hs hu, mul_zero, sub_zero, power_rule h]

theorem special (x s : A) (a : ℕ) :
    secondDiff x 0 (s*0) (a+2) = x^a := by
  induction a with
  | zero => simp [secondDiff, firstDiff]
  | succ a ih =>
    simp only [secondDiff, mul_zero, zero_mul, add_zero] at ih ⊢
    rw [firstDiff, ih, zero_pow (by omega), add_zero, pow_succ']

end NodeCompare

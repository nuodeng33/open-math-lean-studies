import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GraphPay

/-- The modulus is zero on a free entry. -/
def modulus (p q : ℤ) : ℤ := Int.gcd p q

def left (p q x : ℤ) : ℤ := -Int.gcdA p q * (x / modulus p q)

def right (p q x : ℤ) : ℤ := -Int.gcdB p q * (x / modulus p q)

theorem reduce (p q x : ℤ) :
    x + p * left p q x + q * right p q x = x % modulus p q := by
  unfold left right
  have h := Int.emod_add_mul_ediv x (modulus p q)
  have ha : modulus p q = p * Int.gcdA p q + q * Int.gcdB p q :=
    Int.gcd_eq_gcd_ab p q
  calc
    _ = x - (p * Int.gcdA p q + q * Int.gcdB p q) * (x / modulus p q) := by ring
    _ = _ := by rw [← ha]; linarith

theorem left_zero (p x : ℤ) (hp : 0 < p) :
    left p 0 x = -(x / p) := by
  have h := reduce p 0 x
  have m : modulus p 0 = p := by
    simp [modulus, abs_of_pos hp]
  rw [m, zero_mul, add_zero] at h
  apply mul_left_cancel₀ hp.ne'
  linarith [Int.emod_add_mul_ediv x p]

theorem linked {p q x y : ℤ} (hp : 0 < p) (hq : 0 < q)
    (h : p * x = q * y) :
    x + q * left p 0 y = x % modulus 0 q := by
  rw [left_zero p y hp]
  have m : modulus 0 q = q := by
    simp [modulus, abs_of_pos hq]
  have hd : x / q = y / p := by
    have h₁ := Int.mul_ediv_mul_of_pos_left x q hp
    have h₂ := Int.mul_ediv_mul_of_pos_left y p hq
    rw [← h₁, ← h₂, mul_comm x p, h, mul_comm y q, mul_comm p q]
  rw [m, ← hd]
  linarith [Int.emod_add_mul_ediv x q]

end GraphPay

import Mathlib.Tactic.Ring

/-! Numerical slack and equality of classes after an injective restriction
comparison at a specified truncation. -/
namespace ThickBalance

theorem capacity {q s c C d m e j : ℕ}
    (hs : s*d ≤ C*e) (he : 0 < e) (_hd : 0 < d)
    (h₁ : 4*q*C^2*e < m*d^2) (h₂ : 4*c*C < m*d) (h₃ : m ≤ 2*j) :
    (q*s+c)*s < j*e := by
  have u : 4*q*s^2 < m*e := by
    apply Nat.lt_of_mul_lt_mul_right (a := d^2)
    calc
      _ = 4*q*((s*d)*(s*d)) := by ring
      _ ≤ 4*q*((C*e)*(C*e)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hs hs)
      _ = 4*q*C^2*e*e := by ring
      _ < m*d^2*e := Nat.mul_lt_mul_of_pos_right h₁ he
      _ = _ := by ring
  have v : 4*c*s < m*e := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    calc
      _ = 4*c*(s*d) := by ring
      _ ≤ 4*c*(C*e) := Nat.mul_le_mul_left _ hs
      _ = 4*c*C*e := by ring
      _ < m*d*e := Nat.mul_lt_mul_of_pos_right h₂ he
      _ = _ := by ring
  have w := Nat.mul_le_mul_right e h₃
  have eq : 4*((q*s+c)*s) = 4*q*s^2 + 4*c*s := by ring
  have eq' : 2*j*e = 2*(j*e) := by ring
  omega

theorem force {q s c C d m e j : ℕ} {U V T : Type*} (read : U → V)
    (test : V → T) (sep : Function.Injective test)
    (hs : s*d ≤ C*e) (he : 0 < e) (hd : 0 < d)
    (h₁ : 4*q*C^2*e < m*d^2) (h₂ : 4*c*C < m*d) (h₃ : m ≤ 2*j)
    (x y : U) (agreement : test (read x) = test (read y))
    (divisor : read x = read y → x ≠ y → j*e ≤ (q*s+c)*s) : x = y := by
  by_contra h
  exact (Nat.not_le_of_lt (capacity hs he hd h₁ h₂ h₃)) (divisor (sep agreement) h)

end ThickBalance

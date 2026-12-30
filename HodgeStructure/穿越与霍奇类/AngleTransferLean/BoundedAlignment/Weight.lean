import Mathlib.Tactic.Ring

namespace BoundedAlignment

def scaled (n x : Int) := x*(n-x)

def excess (n a b c d : Int) : Int :=
  scaled n a + scaled n b + scaled n c + scaled n d -
    (scaled n (a+b)+scaled n (a+c)+scaled n (a+d))

theorem factor_excess (n a b c d : Int) :
    excess n a b c d = 2*a*(a+b+c+d-n) := by
  unfold excess scaled
  ring

theorem inactive (n a b c d : Int) (h : a+b+c+d=n) :
    excess n a b c d = 0 := by
  rw [factor_excess,h,sub_self,mul_zero]

theorem active_two (n a b c d : Int) (h : a+b+c+d=2*n) :
    excess n a b c d = 2*a*n := by
  rw [factor_excess,h]
  ring

theorem doubled_split (n a b c d : Int) (h : a+b+c+d=2*n) :
    (n-a-b)+(n-a-c)+(n-a-d) = n-2*a := by omega

theorem m_bounds (n a b c d : Int) (h : a+b+c+d=2*n) (ord : a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (low : a < n-d) :
    a+b<n ∧ a+c<n ∧ a+d<n ∧ n<b+c := by omega

theorem static_limit (n f : Nat) (arith : n^3 ≤ 24*f^4) (avg : 2*f ≤ 21*6*8) :
    n < 16000 := by
  have fle : f ≤ 504 := by omega
  have hi := Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left fle 4)
  by_cases h : n < 16000
  · exact h
  have lo := Nat.pow_le_pow_left (show 16000 ≤ n by omega) 3
  omega

end BoundedAlignment

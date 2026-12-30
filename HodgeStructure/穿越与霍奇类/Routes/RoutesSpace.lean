import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

namespace Routes

def f (d : ℕ) : ℤ := 5 ^ d

structure Room (V : Type*) where
  q : V → ℤ
  b : V → V → ℤ
  zero : V
  mul : ℤ → V → V
  sub : ℤ → ℤ → ℤ → ℤ → V
  q0 : q zero = 0
  b0 (y) : b zero y = 0
  symm (x y) : b x y = b y x
  qm (c x) : q (mul c x) = c^2 * q x
  bm (c x y) : b (mul c x) y = c * b x y
  nd (x) : (∀ y, (5 : ℤ) ∣ b x y) → ∃ u, x = mul 5 u
  qs (i j k l) : q (sub i j k l) = i^2-j^2-k^2-l^2
  bs (i j k l I J K L) :
    b (sub i j k l) (sub I J K L) = 2*(i*I-j*J-k*K-l*L)

structure Row (V : Type*) where
  z : ℤ
  n : V
  k : ℤ

end Routes

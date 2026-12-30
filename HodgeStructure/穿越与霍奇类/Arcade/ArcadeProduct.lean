import ArcadeGraph
import Mathlib.Algebra.Module.Basic

namespace AbelSurface
variable {R : Type*} [Ring R] (e : ℕ → R)

theorem isolated (h : Law e) (i j : Bool) :
    expand e (term i j) =
      if i then 0 else if j then -word e order12 else 0 := by
  rw [evaluate e h,survivors]
  cases i <;> cases j <;> simp [printed,result]

theorem combine (h : Law e) (m n : ℤ) :
    expand e U * expand e V * (expand e (T false) - m • expand e (T true)) *
    expand e W * expand e Z * (expand e (D false) + n • expand e (D true))
    = n • (-word e order12) := by
  simp only [mul_sub,sub_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  have a := isolated e h false false
  have b := isolated e h false true
  have c := isolated e h true false
  have d := isolated e h true true
  simp only [term,expand_times, Bool.false_eq_true,ite_false,ite_true] at a b c d
  rw [a,b,c,d]
  simp

end AbelSurface

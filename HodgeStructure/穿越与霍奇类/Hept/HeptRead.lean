import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

namespace Heptad
open Polynomial
noncomputable section

abbrev P := ℤ[X]

def triple (a b c : ℤ) : P := C a + C b*X + C c*X^2

def U : P := 4+3*X+11*X^2
def V : P := -3+8*X-7*X^2
def W : P := -1-11*X-4*X^2
def F : P := X^3+1

def ok (a b c : P) := F ∣ U*a+V*b+W*c

theorem total : U+V+W=0 := by
  unfold U V W
  ring

theorem diagonal (a : P) : ok a a a := by
  simp [ok,←add_mul,total]

theorem remove_last {a b c : P} (h : ok a b c) : ok (a-c) (b-c) 0 := by
  have e : U*(a-c)+V*(b-c)+W*0 = U*a+V*b+W*c := by
    linear_combination -c * total
  unfold ok
  rw [e]
  exact h

theorem ordinary {a b k : P} (h : U*a+V*b = F*k) :
    12*a.eval (-1)-18*b.eval (-1) = 0 := by
  have e := congrArg (eval (-1)) h
  simp only [U,V,F,eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_one,eval_ofNat,
    eval_neg] at e
  linear_combination e

theorem tangent {a b k : P} (h : U*a+V*b = F*k) :
    -19*a.eval (-1)+12*(derivative a).eval (-1)+22*b.eval (-1)-
      18*(derivative b).eval (-1) = 3*k.eval (-1) := by
  have e := congrArg (eval (-1)) (congrArg derivative h)
  rw [map_add, derivative_mul, derivative_mul, derivative_mul] at e
  norm_num [U,V,F,derivative_mul] at e
  linear_combination e

theorem read {a b c : P} (h : ok a b c) :
    (3:ℤ) ∣ a.eval (-1) - c.eval (-1) ∧
    (3:ℤ) ∣ b.eval (-1) - c.eval (-1) := by
  obtain ⟨k,hk⟩ := remove_last h
  rw [mul_zero,add_zero] at hk
  have he := ordinary hk
  have hf := tangent hk
  rw [eval_sub,eval_sub] at he hf
  omega

end
end Heptad

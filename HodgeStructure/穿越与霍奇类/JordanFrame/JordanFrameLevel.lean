import JordanFrameEdge
import Mathlib.Tactic.NoncommRing

namespace JordanFrame

variable {R : Type*} [Ring R]

structure Parameter (t : R) : Prop where
  moves : ∀ x, t*x=x*t
  sq : t*t=0

def deriv (n D : R) : ℕ → R
  | 0 => 0
  | i+1 => deriv n D i * n + n^i*D

variable {t n D H W : R}

theorem no_square (h : Parameter t) (a b : R) :
    t*a*(t*b) = 0 := by rw [← mul_assoc,h.moves a,mul_assoc a t t,h.sq,mul_zero,zero_mul]

theorem expand_pair (h : Parameter t) (n D W H : R) :
    (n+t*D)*(W+t*H)=n*W + t*(n*H+D*W) := by
  rw [add_mul,mul_add,mul_add,no_square h,add_zero,
      ← mul_assoc n t H,← h.moves n,mul_assoc t n H,mul_assoc t D W]
  simp only [mul_add,add_assoc]

theorem jet_power (h : Parameter t) (n D : R) (a : ℕ) :
    (n+t*D)^a=n^a + t*deriv n D a := by
  induction a with
  | zero => simp [deriv]
  | succ a ih =>
    rw [pow_succ,ih,expand_pair h,deriv,pow_succ,add_comm (n^a*D)]

theorem deriv_tail (n D : R) (a b : ℕ)
    (h : ∀ i, i<a → n^i*D*n^(a-1-i+b)=0) : deriv n D a * n^b=0 := by
  induction a generalizing b with
  | zero => simp [deriv]
  | succ a ih =>
    rw [deriv,add_mul,mul_assoc,← pow_succ',ih (b+1),zero_add]
    · simpa using h a (by omega)
    · intro i hi
      rw [show a-1-i+(b+1)=(a+1)-1-i+b by omega]
      exact h i (by omega)

theorem jet_vanish (h : Parameter t) {a : ℕ} (ha : n^a=0)
    (ht : ∀ i, n^i*D*n^(a-1-i)=0) : (n+t*D)^a=0 := by
  have d := deriv_tail n D a 0 (fun i _ => ht i)
  rw [pow_zero,mul_one] at d
  rw [jet_power h,d,ha,mul_zero,zero_add]

end JordanFrame

import LadderForce
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

variable {A : Type*} [Ring A] [Algebra ℚ A] {D p : A}

omit [Algebra ℚ A] in
theorem powRight (h : D*p = p*D) (n : ℕ) :
    p^n*D = D*p^n := (Commute.pow_left (show Commute p D from h.symm) n).eq

theorem squareShift (h : D*p = p*D) (hz : D*D = 0) (t : ℚ) (n : ℕ) :
    (D + t • p)^(n+1) =
      (t^(n+1)) • p^(n+1) + (((n:ℚ)+1)*t^n) • (D*p^n) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    have he : D*p^n*D = 0 := by rw [mul_assoc,powRight h,←mul_assoc,hz,zero_mul]
    rw [pow_succ (D + t • p),ih]
    simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,he,smul_zero,
      powRight h, mul_assoc, ←pow_succ, Nat.cast_succ]
    module

variable {B : Type*} [Ring B] [Algebra ℚ B]

theorem traceStep (τ : A →ₗ[ℚ] B) (P : B)
    (h : D*p = p*D) (hz : D*D = 0)
    (hr : ∀ n : ℕ, τ (p^(n+1)) = r • P^(n+1))
    (hm : ∀ n : ℕ, τ (D*p^n) = m • P^(n+1))
    (hr' : r ≠ 0) (n : ℕ) :
    τ ((D + (-f/r) • p)^(n+1)) =
      (((-f/r)^n)*(((n:ℚ)+1)*m-f)) • P^(n+1) := by
  rw [squareShift h hz,map_add,map_smul,map_smul,hr,hm,smul_smul,smul_smul,←add_smul]
  congr 1
  rw [pow_succ]
  field_simp
  ring

end SlopeOrders

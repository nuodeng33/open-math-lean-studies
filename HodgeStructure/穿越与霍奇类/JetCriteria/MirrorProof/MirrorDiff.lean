import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Mirror

structure Flow (K : Type*) [Field K] where
  D : K → K
  one : D 1 = 0
  sub : ∀ a b, D (a - b) = D a - D b
  prod : ∀ a b, D (a * b) = D a * b + a * D b

namespace Flow
variable {K : Type*} [Field K] (F : Flow K)

theorem power (x : K) (m : ℕ) :
    F.D (x^(m+1)) = ((m:K)+1) * x^m * F.D x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, F.prod, ih, Nat.cast_succ, pow_succ]
    ring

theorem stationary (h : K) (hh : F.D h = 0) (d : ℕ) :
    F.D (h^d) = 0 := by
  cases d with
  | zero => simpa using F.one
  | succ m => rw [F.power, hh, mul_zero]

variable [CharZero K]
theorem cancel (x y h : K) (m : ℕ) (hh : F.D h = 0)
    (hu : h ≠ 0) (hy : F.D y ≠ 0) (der : F.D x = h * F.D y)
    (eq : 1 - x^(m+1) = h^(m+1) * (1 - y^(m+1))) :
    x^m = (h*y)^m := by
  have hn : (m:K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have e := congrArg F.D eq
  rw [F.sub, F.one, F.power, F.prod, F.stationary h hh, F.sub, F.one, F.power,
      der, pow_succ] at e
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn hu) hy)
  rw [mul_pow]
  linear_combination -e

theorem powers (x z : K) (m : ℕ) (hz : F.D z ≠ 0)
    (der : F.D x = F.D z) (eq : x^(m+1) = z^(m+1)) :
    x = z := by
  have hn : (m:K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have e := congrArg F.D eq
  rw [F.power, F.power, der] at e
  have eq' := mul_left_cancel₀ hn (mul_right_cancel₀ hz e)
  have z0 : z ≠ 0 := by
    intro h
    apply hz
    rw [h, ← sub_self (1:K), F.sub, sub_self, sub_self]
  rw [pow_succ, pow_succ z, eq'] at eq
  exact mul_left_cancel₀ (pow_ne_zero m z0) eq

theorem rigid (x y h : K) (m : ℕ) (hh : F.D h = 0)
    (hu : h ≠ 0) (hy : F.D y ≠ 0) (der : F.D x = h * F.D y)
    (eq : 1 - x^(m+2) = h^(m+2) * (1 - y^(m+2))) :
    x = h*y ∧ h^(m+2) = 1 ∧ x^(m+2) = y^(m+2) := by
  have e := F.cancel x y h (m+1) hh hu hy der eq
  have dz : F.D (h*y) = h * F.D y := by rw [F.prod, hh, zero_mul, zero_add]
  have ez : F.D (h*y) ≠ 0 := dz.symm ▸ mul_ne_zero hu hy
  have ex := F.powers x (h*y) m ez (der.trans dz.symm) e
  rw [ex, mul_pow] at eq
  have ec : h^(m+2) = 1 := by linear_combination -eq
  exact ⟨ex, ec, by rw [ex, mul_pow, ec, one_mul]⟩

end Flow
end Mirror

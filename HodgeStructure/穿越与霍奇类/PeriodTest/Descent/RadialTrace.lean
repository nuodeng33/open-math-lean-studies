import TraceTransfer
import Mathlib.Data.Nat.Factorial.Basic

/-! Radial reduction with exact factorial normalization in all positive weights. -/
namespace RelativeDescent
variable {V : Type*} [AddCommGroup V]

structure Cone (V : Type*) [AddCommGroup V] where
  d : V →+ V
  t : V →+ V
  i : V →+ V
  f : V →+ V
  g : V →+ V
  left : ∀ v, g (f v) = v
  right : ∀ v, f (g v) = v
  gt : ∀ v, g (t v) = t (g v)
  leib : ∀ v, d (f v) = f (d v) + t v
  radial : ∀ v, i (t v) = f v - t (i v)

namespace Cone
variable (B : Cone V)

theorem inverseRule (v : V) : B.d (B.g v) = B.g (B.d v) - B.g (B.g (B.t v)) := by
  have h := congrArg B.g (B.leib (B.g v))
  rw [B.right, map_add, B.left, ← B.gt] at h
  exact (eq_sub_iff_add_eq).mpr h.symm

def inv (B : Cone V) : ℕ → (V →+ V)
  | 0 => AddMonoidHom.id V
  | j+1 => B.g.comp (B.inv j)

theorem zeroInv (v : V) : B.inv 0 v = v := rfl
theorem nextInv (j : ℕ) (v : V) : B.inv (j+1) v = B.g (B.inv j v) := rfl

theorem invT (j : ℕ) (v : V) : B.inv j (B.t v) = B.t (B.inv j v) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [B.nextInv, ih, B.gt, B.nextInv]

theorem invF (j : ℕ) (v : V) : B.inv (j+1) (B.f v) = B.inv j v := by
  induction j with
  | zero => exact B.left v
  | succ j ih => rw [B.nextInv, ih, B.nextInv]

theorem invRule (j : ℕ) (v : V) :
    B.d (B.inv j v) = B.inv j (B.d v) - j • B.inv (j+1) (B.t v) := by
  induction j with
  | zero => rw [B.zeroInv, B.zeroInv, zero_smul, sub_zero]
  | succ j ih =>
    rw [B.nextInv j v, B.inverseRule, ih, ← B.invT, map_sub, map_nsmul,
      B.nextInv (j+1), B.nextInv j (B.t v), B.nextInv j (B.d v), succ_nsmul]
    abel

def integral (k : ℕ) (v : V) : V := k.factorial • B.inv (k+1) (B.i v)

theorem factorialStep (k : ℕ) (a : V) :
    (k+1).factorial • a = k.factorial • ((k+1) • a) := by
  rw [Nat.factorial_succ, mul_nsmul]

theorem reduce (k : ℕ) (v : V)
    (cartan : B.i (B.d v) = (k+1) • v - B.d (B.i v)) :
    B.integral k (B.d v) - B.integral (k+1) (B.t v) = -B.d (B.integral k v) := by
  unfold integral
  rw [cartan, B.radial, map_sub, map_nsmul, map_sub, B.invF, factorialStep,
    map_nsmul, B.invRule, nsmul_sub, nsmul_sub, nsmul_sub, nsmul_sub]
  abel

theorem recover (v : V) (hor : B.i v = 0) : B.integral 0 (B.t v) = v := by
  rw [integral, B.radial, hor, map_zero, sub_zero, B.invF, B.zeroInv,
    Nat.factorial_zero, one_nsmul]

end Cone
end RelativeDescent

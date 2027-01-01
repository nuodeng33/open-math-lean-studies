import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing

/-!
An elementary rank-one test for the monodromy relation of a punctured
elliptic curve.  We first commute only normal-ordered words on a single
column.  No simultaneous triangularisation theorem is assumed.
-/

noncomputable section

namespace KSAbel

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (A B : Module.End K V) (v : V) (φ : V →ₗ[K] K)

theorem trace_column (C D : Module.End K V) :
    trace K V (C * φ.smulRight v * D) = φ (D (C v)) := by
  have h : C * φ.smulRight v * D = (φ.comp D).smulRight (C v) := by
    ext x
    simp [smulRight_apply]
  rw [h, trace_smulRight]
  rfl

omit [FiniteDimensional K V] in
theorem step (n : ℕ) :
    A * B ^ (n+1) - B ^ (n+1) * A =
    (A * B ^ n - B ^ n * A) * B + B ^ n * (A * B - B * A) := by
  rw [pow_succ]
  noncomm_ring

theorem trace_row
    (h : A * B - B * A = φ.smulRight v)
    (i : ℕ) (hi : ∀ j : ℕ, (A ^ i) ((B ^ j) v) = (B ^ j) ((A ^ i) v))
    (n k : ℕ) :
    trace K V (A ^ i * (A * B ^ n - B ^ n * A) * B ^ k) =
        (n : K) * φ ((B ^ (k + n - 1)) ((A ^ i) v)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [step, h, mul_add, add_mul, map_add]
    rw [← mul_assoc, mul_assoc _ B (B ^ k), ← pow_succ', ih,
      ← mul_assoc (A ^ i) (B ^ n), trace_column, mul_apply_eq_comp, hi,
      ← mul_apply_eq_comp (B ^ k) (B ^ n), ← pow_add]
    rw [show k + 1 + n - 1 = k + n by omega,
      show k + (n + 1) - 1 = k + n by omega, Nat.cast_succ, add_mul, one_mul]

variable [CharZero K]

theorem moments
    (h : A * B - B * A = φ.smulRight v)
    (i : ℕ) (hi : ∀ j : ℕ, (A ^ i) ((B ^ j) v) = (B ^ j) ((A ^ i) v))
    (j : ℕ) : φ ((B ^ j) ((A ^ i) v)) = 0 := by
  have eq := trace_row A B v φ h i hi (j + 1) 0
  rw [pow_zero, mul_one, mul_sub, map_sub,
    ← mul_assoc, ← pow_succ, ← mul_assoc (A ^ i) (B ^ (j+1)) A, trace_mul_comm K _ A,
    ← mul_assoc, ← pow_succ', sub_self, zero_add, Nat.add_sub_cancel] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))

end KSAbel
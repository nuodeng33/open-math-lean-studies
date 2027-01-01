import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
The signed affine tail of the Euler function of the symmetric powers.
Only the coefficients entering a fixed convolution need to be specified.
-/

namespace AbelVolume

open Polynomial

variable {R : Type*} [CommRing R]

def SignedTail (T : R[X]) (b : R) (N : ℕ) : Prop :=
  ∀ j ≤ N, T.coeff j = (-1 : R) ^ j * (b + j)

theorem step (T : R[X]) (m j : ℕ) :
    (T * (1 + X) ^ (m+1)).coeff (j+1) =
    (T * (1 + X) ^ m).coeff (j+1) + (T * (1 + X) ^ m).coeff j := by
  rw [pow_succ, ← mul_assoc, mul_add, mul_one, coeff_add, coeff_mul_X]

theorem second {T : R[X]} {b : R} {N j : ℕ}
    (h : SignedTail T b N) (hj : j + 2 ≤ N) :
    (T * (1 + X) ^ 2).coeff (j+2) = 0 := by
  rw [step T 1 (j+1), step T 0 (j+1), step T 0 j]
  simp only [pow_zero, mul_one]
  rw [h (j+2) hj, h (j+1) (by omega), h j (by omega)]
  simp only [pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem finite_difference {T : R[X]} {b : R} {N k n : ℕ}
    (h : SignedTail T b N) (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ N) :
    (T * (1 + X) ^ k).coeff n = 0 := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [Nat.add_comm] at hn ⊢
      exact second h hn
  | succ k hk ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [step, ih (by omega) hn, ih (by omega) (by omega), add_zero]

theorem at_top {T : R[X]} {b : R} {N : ℕ}
    (h : SignedTail T b N) (hn : 2 ≤ N) :
    (T * (1 + X) ^ N).coeff N = 0 :=
  finite_difference h hn le_rfl le_rfl

end AbelVolume

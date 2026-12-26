module

public import TensorFrontiers.TR19.Effective.Linear
public import TensorFrontiers.TR19.Effective.Projection

/-! The unconditional, fully arithmetic branch for arbitrary positive mode sizes. -/

@[expose] public section
set_option autoImplicit false
open Polynomial

namespace TensorFrontiers.TR19.Effective

theorem valid_projection : ValidBound projectBound :=
  fun h => project_bound h

/-- Explicit integer coefficients and rational bounds. The worst-case
sizes are enormous. Computing the data never calls an optimizer over reals. -/
def arithmetic {d : ℕ} (n : Fin d → ℕ) : Output := enumerate projectBound n

theorem arithmetic_correct {d : ℕ} (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) :
    (arithmetic n).Identifies (tau n ^ 2) :=
  enumerate_correct _ _ valid_projection hn

/-- Ordinary Horner evaluation, with the constant coefficient first. -/
theorem horner (xs : List ℤ) (s : ℝ) :
    xs.foldr (fun (z : ℤ) (acc : ℝ) => (z : ℝ) + s * acc) (0:ℝ) =
      (decode xs).eval₂ (Int.castRingHom ℝ) s := by
  induction xs with
  | nil => simp [decode]
  | cons x xs ih =>
    rw [List.foldr_cons,ih,decode,eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
    exact add_comm _ _

end TensorFrontiers.TR19.Effective

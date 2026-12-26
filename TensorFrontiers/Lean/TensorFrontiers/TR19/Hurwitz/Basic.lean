module

public import TensorFrontiers.TR19.Quaternion.Bounds
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Orthogonal multiplication and Hurwitz–Radon dimensions

The first variable supplies the coefficients of a square matrix pencil.
There are `k - 1` imaginary generators when one of the `k` slices is the
identity. The divisibility test also makes sense at matrix dimension zero.
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19

open scoped Matrix

/-- A real orthogonal multiplication of type `[k,q,q]`. -/
def OrthMul (k q : ℕ) : Prop :=
  ∃ A : Square.Family k q, ∀ x y,
    Pencil.vecSq (y ᵥ* Square.combine A x) = Pencil.vecSq x * Pencil.vecSq y

/-- Basic module dimension for `s` anticommuting skew generators. -/
def hrDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 4
  | 4 => 8
  | 5 => 8
  | 6 => 8
  | 7 => 8
  | s + 8 => 16 * hrDim s

theorem hrDim_add_eight (s : ℕ) : hrDim (s + 8) = 16 * hrDim s := by
  rw [hrDim]

/-- The divisibility form of the Hurwitz–Radon condition. -/
def HRAdmissible (k q : ℕ) : Prop := hrDim (k - 1) ∣ q

/-- The Hurwitz–Radon number on positive matrix dimensions. -/
def rho (q : ℕ) : ℕ := 8 * (q.factorization 2 / 4) + 2 ^ (q.factorization 2 % 4)

end TensorFrontiers.TR19

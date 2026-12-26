module

public import TensorFrontiers.TR19.Small.Table
import Mathlib.Tactic.NormNum

/-! The octonion multiplication table and its integral polarization identity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset TensorFrontiers.TR19.Pencil
open scoped Matrix

namespace TensorFrontiers.TR19.Small.Octonion

/-- Basis multiplication sends the pair i,j to their binary exclusive-or.
The coefficient sign is specified separately. -/
def index (i j : Fin 8) : Fin 8 :=
  ⟨i.val ^^^ j.val, (by decide +kernel : ∀ s t : Fin 8, (s.val ^^^ t.val) < 8) i j⟩

/-- The seven oriented lines are 123, 145, 176, 246, 257, 347, 365.
Row i is byte i, starting with the least significant byte.
Its bit j is set exactly when the sign of the product is negative. -/
def sign (i j : Fin 8) : ℤ :=
  if (((0xb2d8741eacc66a00 : ℕ) >>> (8 * i.val + j.val)) &&& 1) = 0 then 1 else -1

def row (i j : Fin 8) : Fin 8 → ℝ := Pi.single (index i j) (sign i j : ℝ)

private def coeff (i j u v : Fin 8) : ℤ :=
  if index i j = index u v then sign i j * sign u v else 0

/- A finite check of the polarized multiplication identity on basis vectors. -/
set_option maxHeartbeats 1200000 in
private theorem checked :
    ∀ i u j v : Fin 8, coeff i j u v + coeff u j i v =
      if i = u then (if j = v then 2 else 0) else 0 := by
  decide +kernel

private theorem row_dot (i j u v : Fin 8) :
    row i j ⬝ᵥ row u v = (coeff i j u v : ℝ) := by
  unfold row
  rw [single_dotProduct]
  by_cases h : index i j = index u v
  · simp [coeff, h]
  rw [Pi.single_apply]
  simp [coeff, h]

theorem polarized (i u j v : Fin 8) :
    row i j ⬝ᵥ row u v + row u j ⬝ᵥ row i v =
      if i = u then (if j = v then 2 else 0) else 0 := by
  rw [row_dot, row_dot, ← Int.cast_add, checked]
  split_ifs <;> norm_num

theorem sign_sq (i j : Fin 8) : (sign i j : ℝ) ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

end TensorFrontiers.TR19.Small.Octonion

module

public import TensorFrontiers.TR19.Quaternion.Composition
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Octonionic blocks

The table records the coordinate and sign of each matrix entry in the map
`x ↦ x * conjugate(v)` on the real octonions. Its first output is the dot
product. A polynomial identity verifies multiplicativity of the squared norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Square

open Pencil
open scoped Matrix

private def pos (i : Fin 8) : Fin 8 × ℝ := (i, 1)
private def neg (i : Fin 8) : Fin 8 × ℝ := (i, -1)

private def table : Matrix (Fin 8) (Fin 8) (Fin 8 × ℝ) :=
  !![pos 0, neg 1, neg 2, neg 3, neg 4, neg 5, neg 6, neg 7;
      pos 1, pos 0, pos 3, neg 2, pos 5, neg 4, neg 7, pos 6;
      pos 2, neg 3, pos 0, pos 1, pos 6, pos 7, neg 4, neg 5;
      pos 3, pos 2, neg 1, pos 0, pos 7, neg 6, pos 5, neg 4;
      pos 4, neg 5, neg 6, neg 7, pos 0, pos 1, pos 2, pos 3;
      pos 5, pos 4, neg 7, pos 6, neg 1, pos 0, neg 3, pos 2;
      pos 6, pos 7, pos 4, neg 5, neg 2, pos 3, pos 0, neg 1;
      pos 7, neg 6, pos 5, pos 4, neg 3, neg 2, pos 1, pos 0]

private def oct : Family 8 8 :=
  fun i => Matrix.of fun j l => if (table j l).1 = i then (table j l).2 else 0

private theorem first_col (i j : Fin 8) : oct i j 0 = (Pi.single i 1 : Fin 8 → ℝ) j := by
  have h : table j 0 = (j, 1) := by fin_cases j <;> rfl
  simp [oct, h, Pi.single_apply]

private theorem entry (v : Fin 8 → ℝ) (j l : Fin 8) :
    combine oct v j l = v ((table j l).1) * (table j l).2 := by
  simp [combine, Matrix.sum_apply, oct]

set_option maxHeartbeats 3000000 in
private theorem oct_norm (v x : Fin 8 → ℝ) :
    vecSq (x ᵥ* combine oct v) = vecSq v * vecSq x := by
  simp [vecSq, Matrix.vecMul, dotProduct, entry, table, pos, neg, Fin.sum_univ_succ]
  ring

theorem profile_eight : Profile 8 8 8 0 := by
  simpa using full_profile oct_norm

theorem profile_seven : Profile 8 7 6 1 := by
  have h := compressed_profile oct_norm first_col
  norm_num at h
  exact h

theorem profile_octonionic (p : ℕ) (hp : p % 8 = 1 ∨ p % 8 = 7) :
    Profile 8 p ((p : ℝ) - 1) 1 := by
  have full : Profile 8 8 (8 : ℕ) 0 := by norm_num; exact profile_eight
  have base1 : Profile 8 1 ((1 : ℕ) - (1 : ℝ)) 1 := by norm_num; exact scalar_profile 7
  have base7 : Profile 8 7 ((7 : ℕ) - (1 : ℝ)) 1 := by norm_num; exact profile_seven
  obtain ⟨b,hb⟩ : ∃ b : ℕ, p = 1 + b * 8 ∨ p = 7 + b * 8 := ⟨p / 8, by omega⟩
  rcases hb with rfl | rfl
  · exact base1.extend full b
  · exact base7.extend full b

end TensorFrontiers.TR19.Square

module

public import TensorFrontiers.TR19.Hurwitz.Numerics
public import TensorFrontiers.TR19.Hurwitz.Periodic
public import TensorFrontiers.TR19.Hurwitz.Profiles
public import TensorFrontiers.TR19.Quaternion.Identity
public import TensorFrontiers.TR19.Quaternion.Octonion

/-!
# Existence for every admissible pair

Use the normed multiplications in dimensions one, two, four and eight,
then apply the composition rule with the octonion block for each group
of eight additional directions.
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19

open Pencil Square
open scoped Matrix

namespace OrthMul

theorem real : OrthMul 1 1 := by
  refine ⟨fun _ => 1, ?_⟩
  intro x y
  simp [combine, vecSq, Matrix.vecMul, dotProduct, mul_pow, mul_comm]

theorem complex : OrthMul 2 2 := real.compose real

theorem quaternion : OrthMul 4 4 := by
  apply Hurwitz.of_profile
  norm_num
  exact profile_four

theorem octonion : OrthMul 8 8 := by
  apply Hurwitz.of_profile
  norm_num
  exact profile_eight

theorem period {k q : ℕ} (h : OrthMul k q) : OrthMul (k + 8) (16 * q) := by
  have h' := h.compose octonion
  rwa [show 2 * q * 8 = 16 * q by ring] at h'

/-- A multiplication on the basic module for `s` skew generators. -/
theorem basic (s : ℕ) : OrthMul (s + 1) (hrDim s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs : 8 ≤ s
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [add_comm 8 r, hrDim_add_eight, show r + 8 + 1 = r + 1 + 8 by omega]
      exact (ih r (by omega)).period
    · have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact real
      · exact complex
      · exact quaternion.restrict (by decide)
      · exact quaternion
      · exact octonion.restrict (by decide)
      · exact octonion.restrict (by decide)
      · exact octonion.restrict (by decide)
      · exact octonion

end OrthMul

/-- Orthogonal multiplications exist in every dimension satisfying the divisibility test. -/
theorem orthMul_of_hrAdmissible (k q : ℕ) (h : HRAdmissible k q) : OrthMul k q := by
  obtain ⟨r,rfl⟩ := h
  exact ((OrthMul.basic (k - 1)).restrict (show k ≤ k - 1 + 1 by omega)).multiple r

theorem orthMul_of_le_rho (k q : ℕ) (hq : 0 < q) (h : k ≤ rho q) : OrthMul k q :=
  orthMul_of_hrAdmissible k q ((hrAdmissible_iff k q hq).mpr h)

end TensorFrontiers.TR19

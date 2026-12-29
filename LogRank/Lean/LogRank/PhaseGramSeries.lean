module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Entrywise exponential of a complex positive semidefinite kernel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix
open scoped ComplexOrder

variable {J : Type} {A : Matrix J J ℂ}

theorem entryPow_pos (h : A.PosSemidef) (d : ℕ) :
    (Matrix.of fun i j => A i j ^ d).PosSemidef := by
  induction d with
  | zero =>
      simpa [vecMulVec] using
        Matrix.posSemidef_vecMulVec_self_star (fun _ : J => (1 : ℂ))
  | succ d ih =>
      convert ih.hadamard h using 1
      ext i j
      simp [pow_succ]

theorem entryExp_pos (h : A.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (A i j)).PosSemidef := by
  let T (d : ℕ) : Matrix J J ℂ := Matrix.of fun i j => A i j ^ d / d.factorial
  have ht : ∀ d, (T d).PosSemidef := by
    intro d
    have hp := (entryPow_pos h d).smul (by positivity : (0 : ℝ) ≤ (d.factorial : ℝ)⁻¹)
    convert hp using 1
    ext i j
    simp [T, Complex.real_smul, div_eq_mul_inv, mul_comm]
  refine PosSemidef.of_hasSum (L := .unconditional ℕ) ?_ ht
  apply Matrix.hasSum_iff.mpr
  intro i j
  rw [Matrix.of_apply, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (A i j)

theorem real_pos_of_complex [Fintype J] {R : Matrix J J ℝ}
    (h : (R.map Complex.ofReal).PosSemidef) : R.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    apply Complex.ofReal_injective
    simpa using h.1.apply i j
  · intro x
    apply Complex.zero_le_real.mp
    simpa [dotProduct, Matrix.mulVec, Complex.ofReal_sum] using
      h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))

end LogRank.PhaseGram

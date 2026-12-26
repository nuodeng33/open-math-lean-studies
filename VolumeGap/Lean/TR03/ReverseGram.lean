module

public import TR03.Model
import Mathlib.Analysis.Matrix.Spectrum

/-! A real orthogonal change of orientation for square Gram products,
including singular squares. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reverse_gram_swap (A : Sq ι) :
    ∃ V : Ortho ι, A * Aᵀ = V.valᵀ * (Aᵀ * A) * V.val := by
  have ha : (A * Aᵀ).IsHermitian := by
    simp [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
  have hb : (Aᵀ * A).IsHermitian := by
    simp [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
  have he := (ha.eigenvalues_eq_eigenvalues_iff hb).mpr (charpoly_mul_comm A Aᵀ)
  let U : Ortho ι := ha.eigenvectorUnitary
  let W : Ortho ι := hb.eigenvectorUnitary
  have h₁ := ha.spectral_theorem
  have h₂ := hb.conjStarAlgAut_star_eigenvectorUnitary
  rw [he, ← h₂,Unitary.conjStarAlgAut_apply,Unitary.conjStarAlgAut_star_apply] at h₁
  have hu : W.val * U.valᵀ ∈ orthogonalGroup ι ℝ := by
    apply (mem_orthogonalGroup_iff' _ _).mpr
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc W.valᵀ,orth,
      one_mul,orth']
  refine ⟨⟨_,hu⟩,?_⟩
  change _ = (W.val * U.valᵀ)ᵀ * _ * (W.val * U.valᵀ)
  rw [transpose_mul,transpose_transpose]
  simp only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc] at h₁ ⊢
  exact h₁

end TR03

import ShortBox
import Mathlib.Algebra.Order.Star.Real

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectrum {H : Matrix ι ι ℝ} (h : H.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      H = U * diagonal h.eigenvalues * Uᵀ := by
  refine ⟨h.eigenvectorUnitary,?_,?_,?_⟩
  · simpa [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using h.eigenvectorUnitary.property.1
  · simpa [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using h.eigenvectorUnitary.property.2
  simpa [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,Function.comp_def] using h.spectral_theorem

theorem root_matrix {S : Matrix ι ι ℝ} (hp : S.PosSemidef) :
    ∃ A : Matrix ι ι ℝ, S = A * Aᵀ := by
  obtain ⟨U,_,_,hu⟩ := spectrum hp.1
  let r := fun i => Real.sqrt (hp.1.eigenvalues i)
  refine ⟨U * diagonal r,?_⟩
  have he : diagonal r * diagonal r = diagonal hp.1.eigenvalues := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hp.eigenvalues_nonneg i))
  rw [transpose_mul,diagonal_transpose,← mul_assoc, mul_assoc U, he]
  exact hu

variable {κ : Type*} [Fintype κ]
theorem orthogonalize (B : Matrix κ ι ℝ) :
    ∃ U : Matrix ι ι ℝ, U * Uᵀ = 1 ∧
      ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (B*U)ᵀ * (B*U) = diagonal d := by
  have hp : (Bᵀ * B).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  obtain ⟨U,hl,hr,he⟩ := spectrum hp.1
  refine ⟨U,hr,hp.1.eigenvalues,hp.eigenvalues_nonneg,?_⟩
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ]
  conv_lhs => rw [he]
  rw [← mul_assoc,← mul_assoc,hl,one_mul,mul_assoc,
     hl,mul_one]

end
end TestCost

module

public import LogRank.BrookBandPrice
public import LogRank.BrookRates

/-! Operator bounds and preimages for an arbitrary diagonal multiplier on the singular axes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression Sobolev
open scoped Classical

namespace RateGram
variable {I : Type} [Fintype I] [DecidableEq I] {K : Matrix I I ℝ} {x f : I → ℝ} {a : ℝ}

theorem by_columns (hk : Kᵀ*K = diagonal x) (hx : ∀ i, x i ≤ a) :
    Cost K a := by
  intro z
  change Moment.test K z ≤ _
  rw [Moment.test_cov,hk,en_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)

theorem by_rows (hk : K*Kᵀ = diagonal x) (hx : ∀ i, x i ≤ a^2) :
    Cost K (a^2) := by
  have he : Kᵀᵀ * Kᵀ = diagonal x := by rwa [transpose_transpose]
  simpa only [transpose_transpose] using (by_columns he hx).transp (sq_nonneg a)

theorem left (hk : K*Kᵀ = diagonal x) (h : ∀ i, f i ^ 2 * x i ≤ a^2) :
    Cost (diagonal f * K) (a^2) := by
  have he : (diagonal f*K)*(diagonal f*K)ᵀ =
      diagonal (fun i => f i ^ 2 * x i) := by
    rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc _ K,
      hk,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  exact by_rows he h

theorem lift (hk : K*Kᵀ = diagonal x) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, f i ^ 2 ≤ a^2 * x i) :
    ∃ C, diagonal f = K*C ∧ Cost C (a^2) := by
  let y : I → ℝ := fun i => f i / x i
  have hy (i : I) : x i * y i = f i := by
    rcases (hx i).eq_or_lt with hi|hi
    · have hz : f i = 0 := by
        have hl := h i
        rw [← hi,mul_zero] at hl
        exact sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))
      rw [← hi,zero_mul,hz]
    exact mul_div_cancel₀ _ hi.ne'
  refine ⟨Kᵀ * diagonal y,?_,?_⟩
  · rw [← Matrix.mul_assoc,hk,diagonal_mul_diagonal,funext hy]
  have hh : Cost (diagonal y*K) (a^2) := by
    apply left hk
    intro i
    rcases (hx i).eq_or_lt with hi|hi
    · rw [← hi,mul_zero]
      exact sq_nonneg _
    rw [sq,mul_assoc,mul_comm (y i) (x i),hy]
    unfold y
    rw [div_mul_eq_mul_div,← sq,div_le_iff₀ hi]
    exact h i
  simpa only [transpose_mul,diagonal_transpose] using hh.transp (sq_nonneg a)

end RateGram

variable {Z : Type} [Fintype Z] {d : ℕ}

theorem kernel_rows (u : Coef Z d) :
    ((Q u)ᵀ * kernel u) * ((Q u)ᵀ * kernel u)ᵀ =
      diagonal (Arc.Sharp.axis (kernel u)).d := by
  have he : kernel u * (kernel u)ᵀ =
      Q u * diagonal (Arc.Sharp.axis (kernel u)).d * (Q u)ᵀ :=
    (Arc.Sharp.axis (kernel u)).eq.trans (by
      unfold BinaryGrowth.rebuild Q
      ext i j
      simp [Matrix.mul_apply,diagonal_apply,mul_ite])
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc _ (kernel u)]
  conv => lhs; lhs; rhs; rw [he]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Q_right,Matrix.one_mul,
    Matrix.mul_assoc,Q_right,Matrix.mul_one]

end LogRank.Square.Fast.Brook

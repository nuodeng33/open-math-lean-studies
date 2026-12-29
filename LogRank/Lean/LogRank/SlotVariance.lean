module

public import LogRank.SlotVarianceGram

/-! Sharp matrix variance for a uniform choice of a basis and a vector in it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotVariance

open Finset Matrix Angle
open scoped Classical Kronecker

variable {T D I J Z : Type} {M : ℝ}

/-- Entrywise uniform average. -/
def meanMat [Fintype Z] (A : Z → Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => PairLaw.mean fun z => A z i j

theorem meanMat_eq [Fintype Z] (A : Z → Matrix I J ℝ) :
    meanMat A = (Fintype.card Z : ℝ)⁻¹ • ∑ z, A z := by
  ext i j
  simp only [meanMat,Matrix.of_apply,PairLaw.as_sum,Matrix.smul_apply,
    smul_eq_mul,Matrix.sum_apply,div_eq_inv_mul]

theorem mass_meanMat [Fintype I] [Fintype J] [Fintype Z] (A : Z → Matrix I J ℝ) :
    mass (meanMat A) = ((Fintype.card Z : ℝ)⁻¹)^2 * mass (∑ z, A z) := by
  rw [meanMat_eq,mass,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  rfl

variable [Fintype T] [Fintype D] [Nonempty D] [Fintype I]

/-- The term subtracted in each basis is the squared Frobenius norm of its
sum divided by the dimension. No symmetry or positivity of the matrix weights is needed. -/
theorem sum_identity (a : T → D → D → ℝ) (W : T × D → Matrix I I ℝ)
    (ha : ∀ p i j, a p i ⬝ᵥ a p j = if i = j then 1 else 0)
    (hu : ∀ p q, p ≠ q → ∀ i j, (a p i ⬝ᵥ a q j)^2 = 1 / (Fintype.card D : ℝ)) :
    mass (∑ z, centered a z ⊗ₖ W z) =
      (∑ z, mass (W z)) - (Fintype.card D : ℝ)⁻¹ * ∑ p, mass (∑ i, W (p,i)) := by
  have hrow (p : T) (i : D) :
      (∑ q, ∑ j, ((centered a (p,i) ⊗ₖ W (p,i)) *
        (centered a (q,j) ⊗ₖ W (q,j))ᵀ).trace) =
      mass (W (p,i)) - (Fintype.card D : ℝ)⁻¹ * ∑ j, (W (p,i) * (W (p,j))ᵀ).trace := by
    rw [sum_eq_single_of_mem p (mem_univ _)]
    · simp only [kron_inner,centered_gram a ha hu,ite_true,sub_mul,ite_mul,
        zero_mul,one_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
      simp [mass]
    intro q _ hq
    simp [kron_inner,centered_gram a ha hu,Ne.symm hq]
  rw [mass_total]
  simp only [Fintype.sum_prod_type,hrow,Finset.sum_sub_distrib,← Finset.mul_sum,mass_total]

/-- A uniform squared Frobenius bound on the weights gives a factor equal to
the reciprocal number of basis vectors across all bases. -/
theorem bound [Nonempty T] (a : T → D → D → ℝ) (W : T × D → Matrix I I ℝ)
    (ha : ∀ p i j, a p i ⬝ᵥ a p j = if i = j then 1 else 0)
    (hu : ∀ p q, p ≠ q → ∀ i j, (a p i ⬝ᵥ a q j)^2 = 1 / (Fintype.card D : ℝ))
    (hW : ∀ z, mass (W z) ≤ M) :
    mass (meanMat (fun z => centered a z ⊗ₖ W z)) ≤
      M / ((Fintype.card D : ℝ) * Fintype.card T) := by
  have hsum : (∑ z, mass (W z)) ≤ (Fintype.card (T × D) : ℝ) * M := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun z _ => hW z)
  have hrest : 0 ≤ (Fintype.card D : ℝ)⁻¹ * ∑ p, mass (∑ i, W (p,i)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => mass_nn _)
  rw [mass_meanMat,sum_identity a W ha hu]
  refine (mul_le_mul_of_nonneg_left ((sub_le_self _ hrest).trans hsum) (sq_nonneg _)).trans_eq ?_
  rw [Fintype.card_prod,Nat.cast_mul]
  field_simp

end LogRank.SlotVariance

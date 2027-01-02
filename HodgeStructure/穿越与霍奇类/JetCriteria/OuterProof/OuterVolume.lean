import OuterAlign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace Outer

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem each (R M : ℝ) (h : I → ℤ) (flip : I → I)
    (opp : ∀ x, h (flip x) = - h x)
    (F : Matrix I I ℂ) (same : ∀ i x, ‖F (flip x) i‖ = ‖F x i‖)
    (readout : ∀ q : I → I,
      R ^ (∑ i, h (q i)).natAbs * ‖∏ i, F (q i) i‖ ≤ M)
    (σ : Equiv.Perm I) :
    R ^ (∑ i, (h i).natAbs) * ‖(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, F (σ i) i‖
      ≤ M := by
  have e := align R M (fun _ : I => h) (fun _ => flip) (fun _ => opp)
      (fun i x => F x i) same readout σ
  rw [Equiv.sum_comp σ (fun i => (h i).natAbs)] at e
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp | hn
  · simpa [hp] using e
  · simpa [hn] using e

theorem volume (R M : ℝ) (radius : 0 ≤ R) (h : I → ℤ) (flip : I → I)
    (opp : ∀ x, h (flip x) = - h x)
    (F : Matrix I I ℂ) (same : ∀ i x, ‖F (flip x) i‖ = ‖F x i‖)
    (readout : ∀ q : I → I,
      R ^ (∑ i, h (q i)).natAbs * ‖∏ i, F (q i) i‖ ≤ M) :
    R ^ (∑ i, (h i).natAbs) * ‖F.det‖ ≤ (Fintype.card I).factorial * M := by
  rw [Matrix.det_apply']
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg radius _))
  rw [Finset.mul_sum]
  have all := fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm I))) =>
    each R M h flip opp F same readout σ
  simpa only [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ M all

end Outer

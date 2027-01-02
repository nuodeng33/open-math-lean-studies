import OuterAlign

noncomputable section
namespace Outer

variable {I J A : Type*} [Fintype I] [Fintype J]

theorem collect (R : ℝ) (radius : 0 ≤ R)
    (m : J → ℝ) (h : I → A → ℤ) (flip : I → A → A)
    (opp : ∀ i x, h i (flip i x) = - h i x)
    (F : J → I → A → ℂ)
    (same : ∀ j i x, ‖F j i (flip i x)‖ = ‖F j i x‖)
    (readout : ∀ j (q : I → A),
      R ^ (∑ i, h i (q i)).natAbs * ‖∏ i, F j i (q i)‖ ≤ m j)
    (q : I → A) :
    R ^ (∑ i, (h i (q i)).natAbs) * ‖∑ j, ∏ i, F j i (q i)‖ ≤ ∑ j, m j := by
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg radius _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => align R (m j) h flip opp (F j) (same j) (readout j) q)

/-- A requested coefficient of nonzero size after adding all parts. -/
theorem common (R : ℝ) (radius : 0 ≤ R)
    (m : J → ℝ) (h : I → A → ℤ) (flip : I → A → A)
    (opp : ∀ i x, h i (flip i x) = - h i x)
    (F : J → I → A → ℂ)
    (same : ∀ j i x, ‖F j i (flip i x)‖ = ‖F j i x‖)
    (readout : ∀ j (q : I → A),
      R ^ (∑ i, h i (q i)).natAbs * ‖∏ i, F j i (q i)‖ ≤ m j)
    (q : I → A) (b : ℝ) (hit : b ≤ ‖∑ j, ∏ i, F j i (q i)‖) :
    R ^ (∑ i, (h i (q i)).natAbs) * b ≤ ∑ j, m j := by
  exact (mul_le_mul_of_nonneg_left hit (pow_nonneg radius _)).trans
    (collect R radius m h flip opp F same readout q)

end Outer

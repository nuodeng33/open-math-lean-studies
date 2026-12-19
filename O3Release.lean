module

public import O3Paper

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {m : ℕ} {lam : ℝ}

namespace Trials.Triangle
/-- The precise slack in the triangular example, before discarding it by
a strict comparator inequality in TrialTriangle. -/
theorem margin (hl : 0 < lam) (hl' : lam ≤ 1/2) :
    1667013*lam/792020000 ≤
      T₁.b * (lam * (1/(199/200:ℝ)-1) * (8/5-lam*(1+1/(199/200:ℝ))/2)) -
      T₁.a * (17*lam/5) := by
  norm_num [T₁]
  nlinarith [mul_le_mul_of_nonneg_left hl' hl.le]

end Trials.Triangle

namespace Rank
/-- A bounded inverse on the column space. We give the norm inequality in
ℓ¹, which is stronger than the same estimate for the Euclidean norm. -/
theorem bounded_inverse {n : ℕ} {U V : Dict (Ambient n) m} {C : Fin m → Code m}
    {e h s : ℝ} (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hh : 0 ≤ h) (hsmall : Real.sqrt m * e ≤ s/2)
    (z : Code m) : ℓ₁ z ≤ coeff m h s * ‖fit U z‖ := by
  obtain ⟨x,rfl⟩ := (invertible H Hrank hs he hsmall).2 z
  have hx : ℓ₁ (mul C x) ≤ h * ℓ₁ x := by
    change (∑ i, |(∑ j, x j • C j) i|) ≤ h * ∑ i, |x i|
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpos (i) : |C j i| = C j i := abs_of_nonneg (H.pos j i)
    simp_rw [abs_mul,hpos]
    rw [← Finset.mul_sum,mul_comm h]
    exact mul_le_mul_of_nonneg_left (H.small j) (abs_nonneg _)
  apply hx.trans
  apply (mul_le_mul_of_nonneg_left (one_two x) hh).trans
  have ht := mul_le_mul_of_nonneg_left (perturb H Hrank he hsmall x)
    (show 0 ≤ coeff m h s by unfold coeff; positivity)
  apply le_trans _ ht
  rw [← mul_assoc,← mul_assoc,coeff]
  rw [show ((2 : ℕ) : ℝ)*Real.sqrt m*h/s*(s/2) = h*Real.sqrt m by field_simp <;> norm_num <;> ring]

end Rank

#print axioms Trials.Triangle.margin
#print axioms Rank.bounded_inverse

end Dictionary

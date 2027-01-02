import PoleRankBound

namespace PoleRank
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem left_test (A : Matrix ι ι ℝ) (I : Finset ι) (x z : ι → ℝ)
    (hn : A.det ≠ 0)
    (hs : ∀ i ∉ I, Aᵀ.cramer z i = 0)
    (hx : ∀ i ∈ I, (A *ᵥ x) i = 0) :
    z ⬝ᵥ x = 0 := by
  have h := Aᵀ.mulVec_cramer z
  rw [mulVec_transpose, det_transpose] at h
  apply (mul_eq_zero.mp (show A.det * (z ⬝ᵥ x) = 0 from ?_)).resolve_left hn
  change A.det • (z ⬝ᵥ x) = 0
  rw [← smul_dotProduct, ← h, ← dotProduct_mulVec]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases hit : i ∈ I
  · rw [hx i hit, mul_zero]
  · rw [hs i hit, zero_mul]

theorem cancel (A : Matrix ι ι ℝ) (I : Finset ι) (x b : ι → ℝ)
    (hn : A.det ≠ 0) (hb : ∀ i ∈ I, b i = (A *ᵥ x) i) :
    ∀ i ∈ I, (A *ᵥ (x - A.det⁻¹ • A.cramer b)) i = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_cramer,
    inv_smul_smul₀ hn]
  exact fun i hi => sub_eq_zero.mpr (hb i hi).symm

theorem gap_ne (A : Matrix ι ι ℝ) (hA : 1 ≤ |A.det|) : A.det ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le zero_lt_one hA)

theorem cancelBound (A : Matrix ι ι ℝ) (b x : ι → ℝ) (H e : ℝ)
    (ha : ∀ i j, |A i j| ≤ H) (hb : ∀ i, |b i| ≤ e)
    (hn : 1 ≤ |A.det|) (i : ι) :
    |x i - (x - A.det⁻¹ • A.cramer b) i| ≤
      ((Fintype.card ι).factorial : ℝ) * (H^(Fintype.card ι - 1) * e) := by
  rw [Pi.sub_apply, sub_sub_cancel, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  have hh : |A.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hh) (cramerBound A b H e ha hb i)

end PoleRank

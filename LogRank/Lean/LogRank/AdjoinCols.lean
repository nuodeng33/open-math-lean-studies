module

public import LogRank.AdjoinScreen

/-! Joint tests formed from two independent column spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Adjoin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A C : Matrix I J ℝ} {B D : Matrix I L ℝ} {a b : ℝ}

def halfCols (A : Matrix I J ℝ) (B : Matrix I L ℝ) := (1/2 : ℝ) • fromCols A B

omit [Fintype J] [Fintype L] in
theorem mul_halfCols (P : Matrix I I ℝ) (A : Matrix I J ℝ) (B : Matrix I L ℝ) :
    P * halfCols A B = halfCols (P*A) (P*B) := by
  rw [halfCols,halfCols,Matrix.mul_smul,Matrix.mul_fromCols]

omit [Fintype I] [Fintype J] [Fintype L] in
theorem sub_halfCols (A C : Matrix I J ℝ) (B D : Matrix I L ℝ) :
    halfCols A B - halfCols C D = halfCols (A-C) (B-D) := by
  rw [halfCols,halfCols,halfCols,← smul_sub]
  congr 1
  ext i j
  cases j <;> rfl

theorem mass_halfCols (hA : Angle.mass A ≤ a) (hB : Angle.mass B ≤ b) :
    Angle.mass (halfCols A B) ≤ a+b := by
  rw [halfCols,adv_mass_smul]
  refine (mul_le_of_le_one_left (Angle.mass_nn _) (by norm_num : (1/2:ℝ)^2 ≤ 1)).trans ?_
  exact (show Angle.mass (fromCols A B) = Angle.mass A + Angle.mass B by
    simp [Angle.mass_sum,Fintype.sum_sum_type,Finset.sum_add_distrib]).trans_le (add_le_add hA hB)

theorem cost_halfCols (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Cost A a) (hB : Cost B b) :
    Cost (halfCols A B) ((1/2:ℝ)^2 * (a+b)) := by
  have hi : Cost (fromCols A B)ᵀ (a+b) := by
    intro v
    rw [add_mul]
    exact (show en ((fromCols A B)ᵀ *ᵥ v) = en (Aᵀ *ᵥ v) + en (Bᵀ *ᵥ v) by
      simp [en_sum,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]).trans_le
        (add_le_add (hA.transp ha v) (hB.transp hb v))
  have hj : Cost (fromCols A B) (a+b) := by
    simpa only [transpose_transpose] using hi.transp (add_nonneg ha hb)
  intro v
  rw [halfCols,smul_mulVec,en_factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj v) (sq_nonneg _)

theorem cost_halfCols_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Cost A a) (hB : Cost B b) :
    Cost (halfCols A B) (a+b) :=
  (cost_halfCols ha hb hA hB).weaken (mul_le_of_le_one_left (add_nonneg ha hb) (by norm_num))

theorem short_halfCols (hA : Contractive A) (hB : Contractive B) : Contractive (halfCols A B) := by
  have hc : Cost (halfCols A B) 1 :=
    (cost_halfCols zero_le_one zero_le_one (cost_one hA) (cost_one hB)).weaken (by norm_num)
  intro v
  exact (hc v).trans_eq (one_mul _)

end LogRank.Adjoin

module

public import LogRank.PrismLiftBase

/-! The aggregate right Gram matrix only pays the rank of the matrix list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

open Compression

theorem reshape_le {B : Matrix H L ℝ} {z : Z → ℝ}
    (he : flat B = Qᵀ *ᵥ z) (hz : en z ≤ 1) (w : L → ℝ) :
    test B w ≤ test (rightShape Q)ᵀ w := by
  apply Square.en_dual _ (test_nonneg _ _)
  intro v
  rw [adjoint,← rightShape_read he v,dotProduct_comm _ w,adjoint]
  have hh : en (pair v z) ≤ en v := by
    rw [en_pair]
    exact mul_le_of_le_one_right (en_nn _) hz
  exact (Angle.cs _ _).trans (mul_le_mul_of_nonneg_left hh (en_nn _))

theorem aggregate (B : Y → Matrix H L ℝ) :
    ∃ A : Matrix L (H × (H × L)) ℝ,
      Angle.mass A = listRank (fun i => flat (B i)) ∧
      ∀ i, flat (B i) ⬝ᵥ flat (B i) ≤ 1 → ∀ w : L → ℝ, test (B i) w ≤ test Aᵀ w := by
  obtain ⟨P,_,hP,hm,hfix⟩ := rank_project (fun i => flat (B i))
  refine ⟨rightShape P,(rightShape_mass P).trans hm,?_⟩
  intro i hi
  apply reshape_le (z := flat (B i)) _ hi
  rw [hP,hfix]

theorem residual_en {W : Angle.Functions L} (P : Angle.Frame W) (w : L → ℝ) :
    en (w - P.op *ᵥ w) ≤ en w := by
  have he : en (P.op *ᵥ w) = w ⬝ᵥ (P.op *ᵥ w) := by
    change test _ _ = _
    rw [test_cov,P.trans,show P.op * P.op = P.op from P.idem]
  rw [en_sub,← he]
  linarith only [en_nn (P.op *ᵥ w)]

theorem residual_zero (A : Matrix L I ℝ)
    (P : Angle.Frame (LinearMap.range A.mulVecLin)) (w : L → ℝ) :
    Aᵀ *ᵥ (w - P.op *ᵥ w) = 0 := by
  have he : P.op * A = A := by
    ext i j
    have hh : A.col j ∈ LinearMap.range A.mulVecLin :=
      ⟨Pi.single j 1,mulVec_single_one _ _⟩
    exact congrFun (P.fix hh) i
  have ht : Aᵀ * P.op = Aᵀ := by
    simpa only [transpose_mul,P.trans] using congrArg Matrix.transpose he
  rw [mulVec_sub,mulVec_mulVec,ht,sub_self]

end LogRank.PrismLift

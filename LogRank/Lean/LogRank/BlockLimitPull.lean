module

public import LogRank.BlockLimitShort

/-! Unit norms and the upper bound on the second moment force equality on the true span of the rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLimit

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] {a : X → I → ℝ}
  {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

variable [Fintype Y] {f : X → Y → Bool} {B : Y → I → ℝ}

theorem pull (H : Labels f a B h) (x : X) (v : I → ℝ) :
    (∑ y, Paths.signed f x y * (v ⬝ᵥ B y)) = (Fintype.card Y:ℝ)*(v ⬝ᵥ a x) := by
  let m := (Fintype.card Y:ℝ)
  let z := (∑ y, Paths.signed f x y * (v ⬝ᵥ B y)) - m*(v ⬝ᵥ a x)
  have he (s : ℝ) : 2*s*z ≤ 0+s^2*(m*(v ⬝ᵥ v)) := by
    have hp (y : Y) :
        1+2*s*(Paths.signed f x y * (v ⬝ᵥ B y)) ≤
          ((a x + s • v) ⬝ᵥ B y)^2 := by
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (a x),H.sign x]
      linarith only [Angle.sign_square f x y,sq_nonneg (s*(v ⬝ᵥ B y))]
    have hv := (sum_le_sum (s := univ) fun y _ => hp y).trans (H.second _)
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at hv
    rw [add_dotProduct,dotProduct_add,dotProduct_add,H.unit,
      dotProduct_smul,smul_dotProduct,sq_smul,dotProduct_comm (a x)] at hv
    simp only [smul_eq_mul] at hv
    unfold z m
    linarith only [hv]
  have hq := RootPrice.quadratic le_rfl he
  apply sub_eq_zero.mp
  change z = 0
  exact sq_eq_zero_iff.mp (le_antisymm (by simpa only [zero_mul] using hq) (sq_nonneg _))

end LogRank.BlockLimit

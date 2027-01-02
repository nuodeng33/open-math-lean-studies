module

public import LogRank.MicaShift

/-! An extra rank-one measurement yields a rank-one increase on the unresolved direction, without a matrix inverse formula. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

theorem shift_pair (hb : 0 ≤ b) (ht : b ≤ t) (hv : en v ≤ 1)
    (x y z : I → ℝ) :
    b*(v ⬝ᵥ (x-y))^2 / 2 ≤ b*(v ⬝ᵥ (x-z))^2 + t*en (z-y) := by
  have h := (Angle.cs v (z-y)).trans
    (mul_le_of_le_one_left (en_nn (z-y)) hv)
  have hh := (mul_le_mul_of_nonneg_left h hb).trans (mul_le_mul_of_nonneg_right ht (en_nn _))
  rw [← sub_add_sub_cancel x z y,dotProduct_add]
  unfold en
  linarith only [hh,mul_nonneg hb (sq_nonneg (v ⬝ᵥ (x-z)-v ⬝ᵥ (z-y)))]

theorem shift_le (hp : Shrink U t P) (hq : Shrink V t Q)
    (hb : 0 ≤ b) (ht : b ≤ t) (hv : en v ≤ 1)
    (he : ∀ x, en (Uᵀ *ᵥ x) + b*(v ⬝ᵥ x)^2 ≤ en (Vᵀ *ᵥ x)) (x : I → ℝ) :
    b / (2*t) * ((v - P *ᵥ v) ⬝ᵥ x)^2 ≤ x ⬝ᵥ ((Q-P) *ᵥ x) := by
  have ht₁ : (v - P *ᵥ v) ⬝ᵥ x = v ⬝ᵥ (x-P *ᵥ x) := by
    rw [sub_dotProduct,dotProduct_sub,Compression.adjoint,hp.symmetric]
  rw [ht₁,sub_mulVec,dotProduct_sub x,div_mul_eq_mul_div,div_le_iff₀
    (mul_pos zero_lt_two hp.pos)]
  linarith only [he (x-Q *ᵥ x),optimum hq x,lower hp x (Q *ᵥ x),
    shift_pair hb ht hv x (P *ᵥ x) (Q *ᵥ x)]

theorem shift (hp : Shrink U t P) (hq : Shrink V t Q)
    (hb : 0 ≤ b) (ht : b ≤ t) (hv : en v ≤ 1)
    (he : ∀ x, en (Uᵀ *ᵥ x) + b*(v ⬝ᵥ x)^2 ≤ en (Vᵀ *ᵥ x)) :
    (Q-P - (b/(2*t)) • vecMulVec (v-P *ᵥ v) (v-P *ᵥ v)).PosSemidef := by
  apply psd_of (by rw [transpose_sub,transpose_sub,hq.symmetric,hp.symmetric,
    transpose_smul,transpose_vecMulVec])
  intro x
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x (v-P *ᵥ v),sub_nonneg]
  simpa [sq] using shift_le hp hq hb ht hv he x

end LogRank.Mica

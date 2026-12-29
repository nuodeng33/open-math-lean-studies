module

public import LogRank.JointPickTilt

/-! Transfer covariance square roots to all real quadratic measurements, including signed measurements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real StatePick
variable {t L s ε θ : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X} {g : X → ℝ} {a : ℝ}

variable {M N D : Matrix Z Z ℝ}

theorem mass_mul [Fintype I] [Fintype J] {D : Matrix I Z ℝ} (hd : Moment.opLE D a)
    (B : Matrix Z J ℝ) : mass (D*B) ≤ a^2 * mass B := by
  rw [← mass_trans,← mass_trans B,mass_sum,mass_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [Moment.test,dotProduct,sq,transpose_apply,Matrix.mul_apply,mulVec,
    Matrix.col_apply] using hd (B.col i)

omit [Fintype X] in
theorem dot_trace (z : Matrix X Z ℝ) (D : Matrix Z Z ℝ) (S : Finset X) :
    ((D*(view z S).rt)*(view z S).rtᵀ).trace =
      Moment.avg S (fun i => z i ⬝ᵥ D *ᵥ z i) := by
  rw [(view z S).rt_symm,Matrix.mul_assoc,(view z S).rt_sq,StatePick.avg,
    Matrix.mul_smul,trace_smul,smul_eq_mul,← Matrix.mul_assoc,trace_mul_comm,
    inv_mul_eq_div]
  rw [Matrix.trace,Moment.avg,← Finset.sum_attach S]
  apply congrArg (· / (S.card:ℝ))
  rw [← Finset.attach_eq_univ]
  apply sum_congr rfl
  intro i _
  rfl

theorem read_diff (hd : Moment.opLE D a) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hm : mass M ≤ 1) (hn : mass N ≤ 1) (hs : mass (M-N) ≤ ε^2) :
    |(D*M*Mᵀ).trace - (D*N*Nᵀ).trace| ≤ 2*ε*a := by
  have h₁ : |(D*M*(M-N)ᵀ).trace| ≤ ε*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_comm (ε^2)]
    exact (trace_cauchy _ _).trans (mul_le_mul
      ((mass_mul hd _).trans (mul_le_of_le_one_right (sq_nonneg _) hm))
      hs (mass_nn _) (sq_nonneg _))
  have h₂ : |(D*(M-N)*Nᵀ).trace| ≤ ε*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_comm (ε^2)]
    exact (trace_cauchy _ _).trans ((mul_le_of_le_one_right (mass_nn _) hn).trans
      ((mass_mul hd _).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))))
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [transpose_sub,Matrix.mul_sub,trace_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub] at h
  simpa only [sub_add_sub_cancel,← two_mul,← mul_assoc] using h

end LogRank.JointPick

module

public import TR03.HardEvent
public import TR03.Sequential
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Testing the residual only against target columns from the head. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α] {l : ι → ℝ}

omit [DecidableEq α] in
theorem row_cost (v : ι → ℝ) (X : Matrix ι α ℝ) :
    noise (diagonal v) X = ∑ i, v i * (X * Xᵀ) i i := by
  unfold noise
  rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,Matrix.trace]
  simp only [diag_apply,diagonal_mul]

omit [DecidableEq α] in
theorem rows_bound (hl : Positive l) (X : Matrix ι α ℝ) (I : Finset ι)
    (v : ↥I → ℝ) (hv : ∀ i, v i ≤ l i.val) :
    noise (diagonal v) (rows X I) ≤ noise (diagonal l) X := by
  have he (i : ↥I) : (rows X I * (rows X I)ᵀ) i i = (X*Xᵀ) i.val i.val := by
    rw [rows_eq]; rfl
  rw [row_cost,row_cost]
  have hn (i : ι) : 0 ≤ (X * Xᵀ) i i := (aat X).diag_nonneg
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun i _ _ => mul_nonneg (hl i).le (hn i)))
  rw [← sum_attach I]
  refine sum_le_sum fun i _ => ?_
  rw [he]
  exact mul_le_mul_of_nonneg_right (hv i) (hn i.val)

omit [DecidableEq κ] in
theorem read (hl : Positive l) (V : Ortho ι) (I H : Finset ι)
    (G : Matrix ι κ ℝ) (T : Matrix κ I ℝ) (hg : G * T = V.val * inc I) :
    ∃ B : Matrix κ H ℝ, noise (diagonal l) (inc H - G * B) ≤ err (gram l V) I := by
  let A := gram l V
  let X := V.valᵀ * inc H
  have hA := gram_pos hl V
  have he : V.val * X = inc H := by unfold X; rw [← Matrix.mul_assoc,orth',Matrix.one_mul]
  have hi : Xᵀ * X = 1 := by
    change (V.valᵀ * inc H)ᵀ * X = 1
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,he,inc_isometry]
  refine ⟨T * (fit A I * X),?_⟩
  have hx : inc H - G * (T * (fit A I * X)) = V.val * miss A I * X := by
    rw [← Matrix.mul_assoc G,hg,miss,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,he]
    simp only [Matrix.mul_assoc]
  rw [hx,noise]
  apply le_trans _ (trace_contract (residual_psd hA I) hi)
  rw [← residual_loss hA I,transpose_mul,transpose_mul V.val]
  unfold A gram
  simp only [Matrix.mul_assoc,le_refl]

end TR03.Hard

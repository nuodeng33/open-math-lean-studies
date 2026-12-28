module

public import LogRank.GapFilter

/-! A matched small coordinate survives four fifths of the residual projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

theorem paid (l : ℕ) : coef l true ^ 2 = reg l/4 := by
  simp only [coef,ite_true,reg,← inv_pow]
  ring

theorem residual_column (l : ℕ) (w : W) :
    (1-stage (vector l) l) w (atom true) = if w = atom true then (4:ℝ)/5 else 0 := by
  have he := shrink_column (stage_shrink (vector l) l) w _ (degree_one_eigen l true)
  rw [mulVec_single_one,col_apply,paid,Pi.single_apply] at he
  rw [Matrix.sub_apply,Matrix.one_apply]
  split
  · next hw =>
    rw [ite_eq_left hw] at he
    apply mul_left_cancel₀ (reg_pos l).ne'
    linarith only [he]
  next hw =>
    rw [ite_eq_right hw] at he
    apply mul_left_cancel₀ (reg_pos l).ne'
    linarith only [he]

theorem degree_two_row (l : ℕ) (i : Bool) (w : W) :
    hankel (vector l) (doubleWord i) w =
      if w = empty Bool 2 then coef l i else 0 := by
  by_cases he : w = empty Bool 2
  · rw [ite_eq_left he,he,vec_empty_column,vec_value]
  rw [ite_eq_right he,hankel,of_apply,ite_eq_right
    (show doubleWord i ≠ empty Bool 2 by simp [doubleWord,empty])]
  have hx := pos_word he
  exact merge_zero_long _ _
    (by have hu : (doubleWord i).val.length = 2 := rfl; omega) _

end LogRank.Gap

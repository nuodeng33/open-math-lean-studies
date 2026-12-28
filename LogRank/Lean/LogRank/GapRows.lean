module

public import LogRank.GapVector

/-! The one-letter rows and columns of the witness Hankel operator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

theorem read_ends (l : ℕ) (a b : W) :
    ((merge Bool 2)ᵀ *ᵥ vector l) (a,b) =
    (if a.val ++ b.val = [false,false] then coef l false else 0) +
    (if a.val ++ b.val = [true,true] then coef l true else 0) := by
  rw [vector,mulVec_add]
  simp only [mulVec,dotProduct,transpose_apply,Pi.single_apply,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,Pi.add_apply]
  simp only [merge,of_apply,doubleWord,ite_mul,one_mul,zero_mul,eq_comm]

theorem vec_empty_column (l : ℕ) (w : W) : hankel (vector l) w (empty Bool 2) = vector l w := by
  by_cases he : w = empty Bool 2
  · subst w
    rw [hankel_empty,vec_off _ _ (by decide)]
  rw [hankel,of_apply,ite_eq_right he,read_ends]
  simp [empty,vector,Pi.single_apply,doubleWord,Subtype.ext_iff]

theorem vec_row (l : ℕ) (w : W) (i : Bool) :
    hankel (vector l) (atom i) w = if w = atom i then coef l i else 0 := by
  rw [hankel,of_apply,ite_eq_right (show atom i ≠ empty Bool 2 by simp [atom,empty]),read_ends]
  cases i <;> simp [atom,Subtype.ext_iff]

theorem vec_col (l : ℕ) (w : W) (i : Bool) :
    hankel (vector l) w (atom i) = if w = atom i then coef l i else 0 := by
  by_cases he : w = empty Bool 2
  · subst w
    rw [hankel_empty]
    simp [empty,atom]
  rw [hankel,of_apply,ite_eq_right he,read_ends]
  have hx (b : Bool) : (w.val ++ (atom i).val = [b,b]) ↔ (i = b ∧ w = atom b) := by
    rw [← List.reverse_inj]
    simp [List.reverse_append,atom,Subtype.ext_iff,
      show w.val.reverse = [b] ↔ w.val = [b] from
        by simpa only [List.reverse_singleton] using
          (List.reverse_inj (xs := w.val) (ys := [b]))]
  cases i <;> simp [hx]

end LogRank.Gap

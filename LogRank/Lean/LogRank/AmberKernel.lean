module

public import LogRank.AmberHankel

/-! A single-label suffix reproduces its unweighted column on exactly the old rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

theorem tag_labels (hd : 1 ≤ d) (i : I) : labels (tag Z hd i) = [i] := rfl

theorem tag_strip (hd : 1 ≤ d) (i : I) : strip (tag Z hd i) = empty Z d := rfl

theorem tag_length (hd : 1 ≤ d) (i : I) : (tag Z hd i).val.length = 1 := rfl

private theorem empty_col [Fintype Z] (v : Coef Z d) (he : v (empty Z d) = 0)
    (a : Key Z d) : hankel v a (empty Z d) = v a := by
  rw [hankel,of_apply]
  split
  · rename_i h
    exact (h ▸ he : v a = 0).symm
  have ha : a.val.length + (empty Z d).val.length ≤ d := a.property
  rw [short_read a _ ha]
  exact congrArg v (Subtype.ext (List.append_nil _))

theorem kernel_entry [Fintype Z] (v : Coef Z d) (a b : Key Z d) :
    kernel v a b = (w a.val.length)⁻¹ * hankel v a b * (w b.val.length)⁻¹ := by
  rw [kernel,up,mul_diagonal,diagonal_mul]

variable [Fintype Z] [Fintype I]
variable {H : Matrix (Key Z d) I ℝ}

private theorem other_rows (H : Matrix (Key Z d) I ℝ) (hd : 1 ≤ d) (i : I)
    (a : Key (Z ⊕ I) d) (ha : a ∉ Set.range (Fold.along d (old Z I))) :
    hankel (marks H) a (tag Z hd i) = 0 := by
  rw [hankel,of_apply]
  split
  · rfl
  rcases le_or_gt (a.val.length + (tag Z hd i).val.length) d with h|h
  · rw [short_read _ _ h]
    apply marks_miss
    intro j hj
    rw [labels_append,tag_labels] at hj
    have hn := congrArg List.length hj
    apply not_old a ha
    simpa using hn
  exact merge_zero_long _ _ h _

theorem marks_kernel (hd : 1 ≤ d)
    (he : ∀ i, H (empty Z d) i = 0)
    (ht : ∀ a : Key Z d, a.val.length = d → ∀ i, H a i = 0) (i : I) :
    (kernel (marks H)).col (tag Z hd i) = Fold.inject d (old Z I) *ᵥ H.col i := by
  funext a
  have hw : w 1 = 1 := by norm_num [w]
  rw [Matrix.col_apply,kernel_entry,tag_length,hw,inv_one,mul_one]
  by_cases ha : a ∈ Set.range (Fold.along d (old Z I))
  · obtain ⟨b,rfl⟩ := ha
    have h₀ : (down Z d *ᵥ H.col i) (empty Z d) = 0 := by
      rw [down_read,Matrix.col_apply,he,mul_zero]
    rw [Fold.inject_mulVec,Fold.along_length,old_hit ht b (tag_labels hd i),tag_strip,
      empty_col _ h₀,down_read,inv_mul_cancel_left₀ (w_pos _).ne']
  rw [Fold.inject_zero _ _ _ ha,other_rows H hd i a ha,mul_zero]

end LogRank.Amber

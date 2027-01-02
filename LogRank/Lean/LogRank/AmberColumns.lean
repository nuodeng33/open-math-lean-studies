module

public import LogRank.AmberHankel

/-! Compare the tested columns before summing the squared operator error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

variable [Fintype Z] [Fintype I]
variable {H : Matrix (Key Z d) I ℝ}

abbrev block (H : Matrix (Key Z d) I ℝ) :=
  (Fold.inject d (old Z I))ᵀ * hankel (marks H)

theorem block_entry (H : Matrix (Key Z d) I ℝ) (a : Key Z d) (b : Key (Z ⊕ I) d) :
    block H a b = hankel (marks H) (Fold.along d (old Z I) a) b :=
  Fold.inject_pull (old Z I) ((hankel (marks H)).col b) a

theorem block_hit (ht : ∀ a : Key Z d, a.val.length = d → ∀ i, H a i = 0)
    {b : Key (Z ⊕ I) d} {i : I} (hb : labels b = [i]) :
    (block H).col b = (hankel (down Z d *ᵥ H.col i)).col (strip b) := by
  funext a
  rw [Matrix.col_apply,Matrix.col_apply,block_entry,old_hit ht a hb]

theorem block_miss (H : Matrix (Key Z d) I ℝ) {b : Key (Z ⊕ I) d}
    (hb : ∀ i, labels b ≠ [i]) : (block H).col b = 0 := by
  funext a
  rw [Matrix.col_apply,block_entry,old_miss H a hb]
  rfl

omit [Fintype I] in
theorem read_column {V : Type} (A : Matrix (Key Z d) V ℝ) (P : Op Z d)
    (x : Coef Z d) (b : V) :
    ((A - P*A)ᵀ *ᵥ x) b = A.col b ⬝ᵥ (x - Pᵀ *ᵥ x) := by
  rw [transpose_sub,transpose_mul,Matrix.sub_mulVec,← mulVec_mulVec,← Matrix.mulVec_sub]
  rfl

end LogRank.Amber

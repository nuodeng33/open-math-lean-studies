module

public import LogRank.AxisSelectors

/-! Summing the actual ranks on the classes of a column label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


variable [Fintype X] [Fintype Y] [Fintype J]

def sectionMatrix (f : X → Y → Bool) (t : Y → J) (j : J) : Matrix X Y ℝ :=
  Matrix.of fun x y => if t y = j then bitMatrix f x y else 0

omit [Fintype J] [Fintype Y] in
theorem section_rank (f : X → Y → Bool) (t : Y → J) (j : J) :
    (sectionMatrix f t j).rank ≤
      (bitMatrix (fun x (z : {y // t y = j}) => f x z.val)).rank := by
  rw [← finrank_span_range_col,← finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  by_cases hy : t y = j
  · apply Submodule.subset_span
    refine ⟨⟨y,hy⟩,?_⟩
    funext x
    simp only [col_apply,sectionMatrix,of_apply,ite_eq_left hy]
    rfl
  rw [show (sectionMatrix f t j).col y = 0 by
    funext x
    simp only [col_apply,sectionMatrix,of_apply,ite_eq_right hy,Pi.zero_apply]]
  exact Submodule.zero_mem _

theorem by_label (f : X → Y → Bool) (t : Y → J)
    (hp : ∀ j, (bitMatrix (fun x (z : {y // t y = j}) => f x z.val)).rank ≤ r) :
    (commMatrix f).rank ≤ Fintype.card J * r := by
  have hs : bitMatrix f = ∑ j, sectionMatrix f t j := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [sectionMatrix,of_apply,sum_ite_eq,mem_univ,ite_true]
  rw [show commMatrix f = bitMatrix f from rfl,hs]
  simpa only [card_univ] using rank_total (sectionMatrix f t) univ
    (fun j => (section_rank f t j).trans (hp j))

end LogRank.Axis

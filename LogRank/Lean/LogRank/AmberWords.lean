module

public import LogRank.AmberBase

/-! Old words are exactly the words with no labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

theorem left_old (l : List Z) :
    (l.map (old Z I)).filterMap getZ = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x :: ·) ih

theorem right_old (l : List Z) :
    (l.map (old Z I)).filterMap getI = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

theorem only_old (l : List (Z ⊕ I)) (h : l.filterMap getI = []) :
    (l.filterMap getZ).map (old Z I) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | inl z =>
      have hh : l.filterMap getI = [] := by simpa [List.filterMap_cons,getI] using h
      rw [List.filterMap_cons]
      change Sum.inl z :: (l.filterMap getZ).map (old Z I) = _
      rw [ih hh]
    | inr i => simp [getI] at h

theorem old_labels (a : Key Z d) :
    labels (Fold.along d (old Z I) a) = [] := right_old a.val

theorem not_old (a : Key (Z ⊕ I) d)
    (ha : a ∉ Set.range (Fold.along d (old Z I))) : labels a ≠ [] := by
  intro h
  exact ha ⟨strip a,Subtype.ext (only_old _ h)⟩

theorem length_strip (a : Key (Z ⊕ I) d) {i : I} (h : labels a = [i]) :
    (strip a).val.length + 1 = a.val.length := by
  have ht : (strip a).val.length + (labels a).length = a.val.length := split_length _
  rw [h,List.length_singleton] at ht
  exact ht

theorem strip_old (a : Key Z d) :
    strip (Fold.along d (old Z I) a) = a := Subtype.ext (left_old a.val)

end LogRank.Amber

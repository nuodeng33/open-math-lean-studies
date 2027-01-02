module

public import LogRank.AmberCentral

/-! Deleting a marker from a suffix preserves the old Hankel column, including truncation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

theorem labels_append (a b : Key (Z ⊕ I) d)
    (h : a.val.length + b.val.length ≤ d) :
    labels (Jet.append a b h) = labels a ++ labels b := by
  simp only [labels,Jet.append,List.filterMap_append]

theorem old_append (a : Key Z d) (b : Key (Z ⊕ I) d)
    (h : (Fold.along d (old Z I) a).val.length + b.val.length ≤ d)
    (h' : a.val.length + (strip b).val.length ≤ d) :
    strip (Jet.append (Fold.along d (old Z I) a) b h) = Jet.append a (strip b) h' := by
  apply Subtype.ext
  change ((a.val.map (old Z I) ++ b.val).filterMap getZ) = a.val ++ b.val.filterMap getZ
  rw [List.filterMap_append,left_old]

theorem short_read [Fintype Z] (a b : Key Z d) (h : a.val.length + b.val.length ≤ d)
    (v : Coef Z d) :
    ((merge Z d)ᵀ *ᵥ v) (a,b) = v (Jet.append a b h) := merge_read a b h v

variable [Fintype Z] [Fintype I]
variable {H : Matrix (Key Z d) I ℝ}

theorem old_miss (H : Matrix (Key Z d) I ℝ) (a : Key Z d) {b : Key (Z ⊕ I) d}
    (hb : ∀ i, labels b ≠ [i]) :
    hankel (marks H) (Fold.along d (old Z I) a) b = 0 := by
  rw [hankel,of_apply]
  split
  · rfl
  rcases le_or_gt ((Fold.along d (old Z I) a).val.length + b.val.length) d with h|h
  · rw [short_read _ _ h]
    apply marks_miss
    intro i
    rw [labels_append,old_labels,List.nil_append]
    exact hb i
  exact merge_zero_long _ _ h _

theorem old_hit (ht : ∀ a : Key Z d, a.val.length = d → ∀ i, H a i = 0)
    (a : Key Z d) {b : Key (Z ⊕ I) d} {i : I} (hb : labels b = [i]) :
    hankel (marks H) (Fold.along d (old Z I) a) b =
    hankel (down Z d *ᵥ H.col i) a (strip b) := by
  have he : Fold.along d (old Z I) a = empty (Z ⊕ I) d ↔ a = empty Z d :=
    ⟨fun h => (Fold.along d (old Z I)).injective h,fun h => congrArg (Fold.along d _) h⟩
  simp only [hankel,of_apply,he]
  split
  · rfl
  have ha := Fold.along_length (old Z I) a
  have hb' := length_strip b hb
  rcases le_or_gt ((Fold.along d (old Z I) a).val.length + b.val.length) d with h|h
  · have h' : a.val.length+(strip b).val.length ≤ d := by omega
    have h₁ : labels (Jet.append (Fold.along d (old Z I) a) b h) = [i] := by
      rw [labels_append,old_labels,List.nil_append,hb]
    rw [short_read _ _ h,short_read _ _ h',marks_hit H h₁,old_append a b h h']
  rw [merge_zero_long _ _ h]
  rcases le_or_gt (a.val.length+(strip b).val.length) d with h'|h'
  · have hl : (Jet.append a (strip b) h').val.length = d := by
      rw [Jet.append,List.length_append]
      omega
    rw [short_read _ _ h',down_read,Matrix.col_apply,ht _ hl i,mul_zero]
  exact (merge_zero_long _ _ h' _).symm

end LogRank.Amber

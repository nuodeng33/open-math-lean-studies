module

public import LogRank.AmberWords

/-! A single marker respects permutation invariance and vanishes on all old words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

private theorem singleton_perm {l r : List I} (hp : l.Perm r) {i : I} (hi : l = [i]) :
    r = [i] := by
  subst l
  have hl := hp.length_eq
  have hm : i ∈ r := hp.mem_iff.mp (by simp)
  cases r with
  | nil => simp at hm
  | cons a r =>
    have h : r = [] := by simpa using hl.symm
    subst r
    simpa using (show i = a from by simpa using hm).symm

variable [Fintype Z]
variable {H : Matrix (Key Z d) I ℝ}

theorem marks_hit (H : Matrix (Key Z d) I ℝ) {a : Key (Z ⊕ I) d} {i : I}
    (ha : labels a = [i]) :
    marks H a = (down Z d *ᵥ H.col i) (strip a) := by rw [marks,ha]

theorem marks_miss (H : Matrix (Key Z d) I ℝ) {a : Key (Z ⊕ I) d}
    (ha : ∀ i, labels a ≠ [i]) : marks H a = 0 := by
  rw [marks]
  split
  · rename_i i hi
    exact (ha i hi).elim
  rfl

theorem marks_empty (H : Matrix (Key Z d) I ℝ) :
    marks H (empty (Z ⊕ I) d) = 0 := rfl

theorem marks_pull [Fintype I] (H : Matrix (Key Z d) I ℝ) :
    (Fold.inject d (old Z I))ᵀ *ᵥ marks H = 0 := by
  funext a
  rw [Fold.inject_pull]
  exact marks_miss H (fun i => by rw [old_labels]; simp)

theorem marks_central (hc : ∀ i, central (H.col i)) :
    central (marks H) := by
  intro a b hp
  have h₁ : (labels a).Perm (labels b) := hp.filterMap getI
  have h₂ : (strip a).val.Perm (strip b).val := hp.filterMap getZ
  by_cases h : ∃ i, labels a = [i]
  · obtain ⟨i,hi⟩ := h
    rw [marks_hit H hi,marks_hit H (singleton_perm h₁ hi),down_read,down_read,
      h₂.length_eq,hc i _ _ h₂]
  have hn : ∀ i, labels a ≠ [i] := not_exists.mp h
  rw [marks_miss H hn,marks_miss H (fun i hi => hn i (singleton_perm h₁.symm hi))]

end LogRank.Amber

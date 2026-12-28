module

public import LogRank.BandsColumns

/-! Two-letter prefixes in a matched cubic block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


theorem flip_row (i : ℕ) (l : A → ℕ) (x y : Letter A) (w : W A) :
    hankel (witness i l) (two y x) w = hankel (witness i l) (two x y) w := by
  have h (a b : Letter A) : two a b ≠ empty _ _ := by simp [two,empty]
  rw [hankel,of_apply,of_apply,ite_eq_right (h y x),ite_eq_right (h x y)]
  exact (central_witness i l).merge_pair _ _ _ _
    ((List.Perm.swap x y []).append_right _)

theorem major_row (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) (two (left a) (right a)) w =
      scale i * (if w = single (mark a) then 1 else 0) := by
  rw [read _ _ _ _ (by simp [two,empty]),sum_eq_single a]
  · simp [six,valAt,Subtype.ext_iff,left,right,mark,small]
  · intro b _ hb
    simp [six,valAt,left,right,mark,small,Ne.symm hb]
  exact fun hn => False.elim (hn (mem_univ _))

theorem minor_row (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) (two (small a) none) w =
      scale (i+l a) * (if w = single (mark a) then 1 else 0) := by
  rw [read _ _ _ _ (by simp [two,empty]),sum_eq_single a]
  · simp [six,valAt,Subtype.ext_iff,left,right,mark,small]
  · intro b _ hb
    simp [six,valAt,left,right,mark,small,Ne.symm hb]
  exact fun hn => False.elim (hn (mem_univ _))

theorem last_row (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) (two (mark a) none) w =
      scale (i+l a) * (if w = single (small a) then 1 else 0) := by
  rw [read _ _ _ _ (by simp [two,empty]),sum_eq_single a]
  · simp [six,valAt,Subtype.ext_iff,left,right,mark,small]
  · intro b _ hb
    simp [six,valAt,left,right,mark,small,Ne.symm hb]
  exact fun hn => False.elim (hn (mem_univ _))

end LogRank.Bands

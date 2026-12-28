module

public import LogRank.BandsRead

/-! The column selected by a site marker and the residual row of its small letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


def twins (x y : Letter A) (w : W A) : ℝ :=
  (if w = two x y then 1 else 0) + (if w = two y x then 1 else 0)

theorem marker_row (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) (single (mark a)) w =
      scale i * twins (left a) (right a) w + scale (i+l a) * twins (small a) none w := by
  rw [read _ _ _ _ (by simp [single,empty]),sum_eq_single a]
  · simp [six,valAt,Subtype.ext_iff,left,right,mark,small,twins]
  · intro b _ hb
    simp [six,valAt,left,right,mark,small,Ne.symm hb]
  exact fun hn => False.elim (hn (mem_univ _))

theorem marker_column (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) w (single (mark a)) =
      scale i * twins (left a) (right a) w + scale (i+l a) * twins (small a) none w := by
  by_cases he : w = empty _ _
  · rw [he,hankel_empty]
    simp [twins,two,empty]
  rw [reflect i l _ _ he (by simp [single,empty]),marker_row]

theorem small_row (i : ℕ) (l : A → ℕ) (a : A) (w : W A) :
    hankel (witness i l) (single (small a)) w =
      scale (i+l a) * twins none (mark a) w := by
  rw [read _ _ _ _ (by simp [single,empty]),sum_eq_single a]
  · simp [six,valAt,Subtype.ext_iff,left,right,mark,small,twins]
  · intro b _ hb
    simp [six,valAt,left,right,mark,small,Ne.symm hb]
  exact fun hn => False.elim (hn (mem_univ _))

end LogRank.Bands

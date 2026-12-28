module

public import LogRank.JetLetters

/-! An additive weight on words. The empty word has weight zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


def wt (w : Z → ℕ) (a : Key Z d) : ℕ := (a.val.map w).sum

def next (w : Z → ℕ) (G : ℕ) : W Z d → ℕ
  | .inl a => w a
  | .inr (_,a) => min G (max 1 (wt w a))

def Active (z : X → Z → ℝ) (a : Z) := ∃ i, z i a ≠ 0

def RangeOK (w : Z → ℕ) (G : ℕ) := ∀ a, 1 ≤ w a ∧ w a ≤ G

theorem wt_nil (w : Z → ℕ) : wt w (empty Z d) = 0 := rfl

theorem wt_old (w : Z → ℕ) (G : ℕ) (a : Key Z d) :
    wt (next w G) (old a) = wt w a := by
  simp only [wt,old,List.map_map,Function.comp_def,next]

theorem bounded_next {w : Z → ℕ} (h : RangeOK w G) (hg : 1 ≤ G) :
    RangeOK (next w G : W Z d → ℕ) G := by
  rintro (a|⟨p,a⟩)
  · exact h a
  exact ⟨le_min hg (le_max_left _ _),min_le_left _ _⟩

theorem wt_nonempty {w : Z → ℕ} (h : RangeOK w G) {a : Key Z d} (ha : a ≠ empty Z d) :
    1 ≤ wt w a := by
  have hn : a.val ≠ [] := fun h => ha (Subtype.ext h)
  unfold wt
  cases he : a.val with
  | nil => exact (hn he).elim
  | cons c s =>
    rw [List.map_cons,List.sum_cons]
    exact (h c).1.trans (Nat.le_add_right _ _)

end LogRank.Grade

module

public import LogRank.TraceCoverProjection

/-! On every test list one may choose a new affine subspace and tolerate mean squared error at inverse temperature. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

/-- Mean squared error is charged in addition to the ordinary radius.
The shift, subspace and approximating points are all local to this list. -/
def Near (t : ℝ) (z : X → Z → ℝ) (a d : ℕ) : Prop :=
  ∃ (h : Z → ℝ) (W : Functions Z) (w : X → Z → ℝ),
    Module.finrank ℝ W ≤ a ∧ (∀ i, w i ∈ W) ∧
    8*t * (∑ i, fair X i * ((z i-h) ⬝ᵥ (z i-h) +
      d*((z i-h-w i) ⬝ᵥ (z i-h-w i)))) ≤ d

theorem Near.small [Nonempty X] (ht : 0 ≤ t) (hd : 0 < d) (h : Near t z a d) :
    Small t z ((a+1)^d) := by
  obtain ⟨v,W,w,ha,hw,hb⟩ := h
  obtain ⟨F⟩ := frameOfSpace W
  let y := fun i => z i-v
  have hl (i : X) : coords F (y i) ⬝ᵥ coords F (y i) ≤ y i ⬝ᵥ y i :=
    (le_add_of_nonneg_right (Angle.nn _)).trans_eq (split F _ _)
  have hh : 8*t * (∑ i, fair X i * (coords F (y i) ⬝ᵥ coords F (y i) +
      d*(y i ⬝ᵥ y i - coords F (y i) ⬝ᵥ coords F (y i)))) ≤ d := by
    apply le_trans _ hb
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (fair_law X |>.1 i)
    refine add_le_add (hl i) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    exact le_trans (sub_le_iff_le_add'.mpr (split F (y i) (y i)).symm.le) (best F _ _ (hw i))
  have he := small_of_loss ht hd (remainder F ht y) hl
    ((Fintype.card_fin _).le.trans ha) hh
  simpa only [Small,y,center] using he

omit [Fintype X] in
theorem captured_of_near (ht : 0 ≤ t) (hd : 0 < d)
    (h : ∀ l : (Fin (dimension a d) → Bool) → X, Near t (z ∘ l) a d) :
    Captured t z a d := fun l => (h l).small ht hd

end LogRank.TraceCover

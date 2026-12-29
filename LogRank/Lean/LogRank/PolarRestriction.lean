module

public import LogRank.SubtableCriterion

/-! The adaptive condition can be tested directly on deterministic complexity of nonempty ordinary restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Subtable

variable {f : X → Y → Bool} {u : ℝ}

def Local (f : X → Y → Bool) (u : ℝ) (c : ℕ) : Prop :=
  ∀ (R : Finset X) (C : Finset Y), R.Nonempty → C.Nonempty →
    ∃ (A : Finset X) (B : Finset Y), A ⊆ R ∧ B ⊆ C ∧ A.Nonempty ∧ B.Nonempty ∧
      1+u ≤ (A.card:ℝ)/R.card + (B.card:ℝ)/C.card ∧ detCommComplexity (cut f A B) ≤ c

theorem Local.adapt (hl : Local f u c) (hw : u ≤ 1) : Adaptive f u c := by
  intro R C
  by_cases hr : R.Nonempty
  · by_cases hc : C.Nonempty
    · obtain ⟨A,B,ha,hb,hu,hv,he,hp⟩ := hl R C hr hc
      have h₁ : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hr
      have h₂ : 0 < (C.card:ℝ) := by exact_mod_cast card_pos.mpr hc
      refine ⟨(A.card:ℝ)/R.card,1-(B.card:ℝ)/C.card,
        (div_le_one h₁).mpr (by exact_mod_cast card_le_card ha),
        sub_nonneg.mpr ((div_le_one h₂).mpr (by exact_mod_cast card_le_card hb)),
        by linarith only [he],A,B,ha,hb,?_,?_,?_⟩
      · exact (div_mul_cancel₀ _ h₁.ne').le
      · rw [sub_sub_cancel,div_mul_cancel₀ _ h₂.ne']
      have ht := Relay.on_image (f := f) hu hv id id ((computes_min (cut f A B)).weaken hp)
      simpa only [Finset.image_id] using ht
    rw [not_nonempty_iff_eq_empty.mp hc]
    exact ⟨1,0,le_rfl,le_rfl,by simpa using hw,R,∅,Subset.rfl,Subset.rfl,by simp,by simp,
      empty f R c⟩
  rw [not_nonempty_iff_eq_empty.mp hr]
  exact ⟨1,0,le_rfl,le_rfl,by simpa using hw,∅,C,Subset.rfl,Subset.rfl,by simp,by simp,
    transpose (empty (Function.swap f) C c)⟩

theorem local_bound [Fintype X] [Fintype Y] (h : Local f u c)
    (hu : 1 ≤ u*2^n) (hw : u ≤ 1) :
    detCommComplexity f ≤ c + 2*Nat.log 2 (commMatrix f).rank + 18*n + 22 ∧
    detCommComplexity f ≤ 3*c + 20*n + 22 :=
  adaptive (h.adapt hw) hu

end LogRank.Polar

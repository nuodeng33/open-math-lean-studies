module

public import LogRank.TallyPartition

/-! An identity submatrix witnesses the row and column bases as well as the lower bound for every one-cover. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable {f : X → Y → Bool} {u : Fin r → X} {v : Fin r → Y}

theorem diag_inj (h : ∀ i j, f (u i) (v j) = decide (i = j)) :
    Function.Injective u ∧ Function.Injective v := by
  constructor
  · intro i j he
    have hh := h i j
    rw [he,h j j] at hh
    exact of_decide_eq_true (hh.symm.trans (decide_eq_true rfl))
  intro i j he
  have hh := h i j
  rw [← he,h i i] at hh
  exact of_decide_eq_true (hh.symm.trans (decide_eq_true rfl))

theorem diag_bound (h : ∀ i j, f (u i) (v j) = decide (i = j))
    (hc : Covers f true k) : r ≤ k := by
  obtain ⟨A,B,hc⟩ := hc
  have hh (i : Fin r) := (hc (u i) (v i)).mp ((h i i).trans (decide_eq_true rfl))
  choose p ha hb using hh
  have hp : Function.Injective p := by
    intro i j he
    apply of_decide_eq_true
    rw [← h]
    exact (hc (u i) (v j)).mpr ⟨p j,he ▸ ha i,hb j⟩
  simpa using Fintype.card_le_of_injective p hp

theorem diag_rank [Fintype X] [Fintype Y]
    (h : ∀ i j, f (u i) (v j) = decide (i = j)) :
    r ≤ (commMatrix f).rank := by
  have hi := rank_pullInputs f u v
  have he : bitMatrix (fun i j => f (u i) (v j)) = 1 := by
    ext i j
    simp [h,Matrix.one_apply]
  rw [he,rank_one,Fintype.card_fin] at hi
  exact hi

theorem diag_frame [Fintype X] [Fintype Y]
    (h : ∀ i j, f (u i) (v j) = decide (i = j))
    (hw : PolygonXC.Width (bitMatrix f) r) :
    Frame f univ univ (univ.image u) (univ.image v) ∧ (univ.image u).card = r := by
  have hi : (univ.image u).card = r := by
    rw [card_image_of_injective _ (diag_inj h).1,card_univ,Fintype.card_fin]
  have hj : (univ.image v).card = r := by
    rw [card_image_of_injective _ (diag_inj h).2,card_univ,Fintype.card_fin]
  have hl : r ≤ dim f (univ.image u) (univ.image v) :=
    diag_rank (u := fun i => ⟨u i,mem_image_of_mem _ (mem_univ i)⟩)
      (v := fun i => ⟨v i,mem_image_of_mem _ (mem_univ i)⟩) h
  have hm := mono f (subset_univ (univ.image u)) (subset_univ (univ.image v))
  have hh : dim f univ univ ≤ r :=
    (rank_pullInputs f Subtype.val Subtype.val).trans (width_rank hw)
  exact ⟨⟨subset_univ _,subset_univ _,hi.trans hj.symm,by omega,by omega⟩,hi⟩

end LogRank.Tally

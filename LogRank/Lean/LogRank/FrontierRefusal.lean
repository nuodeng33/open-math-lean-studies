module

public import LogRank.FrontierRoute

/-! On failure of one orientation select a single sample on which every sufficiently redundant restriction transfers its rank to a costly strip. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable {f : X → Y → Bool}

def Hard (f : X → Y → Bool) (x : Fin (2^n) → X) (d N : ℕ) :=
  ∀ (A : Finset (Fin (2^n))) (c : ℕ), n+1 ≤ A.card →
    rowRank (commMatrix f) x A < A.card → c ≤ N →
    (lost n A.card+5)*A.card ≤ c*(A.card-rowRank (commMatrix f) x A) →
    ∃ T : Finset X, (commMatrix (strip f T)).rank ≤ rowRank (commMatrix f) x A ∧
      d < detCommComplexity (strip f T)+c

theorem refusal [Fintype Y] (hw : ¬ WideChoice f N d) (n : ℕ) :
    ∃ x : Fin (2^n) → X, Hard f x d N := by
  unfold WideChoice Offers at hw
  push Not at hw
  obtain ⟨S,hs,ht⟩ := hw
  let _ : Nonempty ↥S := hs.to_subtype
  obtain ⟨x,hx⟩ := sample (commMatrix (strip f S)) n
  refine ⟨fun i => (x i).val,fun A c ha hr hc he => ?_⟩
  obtain ⟨U,hu,hk⟩ := hx A ha hr c he
  refine ⟨ambient U,?_,ht ⟨c,by omega⟩ _ (Sparse.ambient_subset U) ?_⟩
  · have hi : ∀ u : ↥(ambient U), ∃ v : ↥U, v.val.val = u.val := by
      intro u
      obtain ⟨v,hv,hh⟩ := mem_ambient.mp u.property
      exact ⟨⟨v,hv⟩,hh⟩
    choose w h using hi
    let M := (commMatrix (strip f S)).submatrix (Subtype.val : U → S) id
    have hm : M.submatrix w id = commMatrix (strip f (ambient U)) := by
      ext i j
      change (if f (w i).val.val j then (1:ℝ) else 0) = _
      rw [h]
      rfl
    rw [← hm]
    exact (rank_submatrix_le _ _ _).trans hk
  change S.card ≤ 2^c*(ambient U).card
  simpa only [Fintype.card_coe,ambient,card_map] using hu

end LogRank.Frontier

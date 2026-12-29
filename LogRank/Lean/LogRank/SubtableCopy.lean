module

public import LogRank.SubtableWidth

/-! Repetitions allow either player to use the entire prescribed alphabet without changing rank or cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem replicate [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hx : Fintype.card X ≤ m) (hy : Fintype.card Y ≤ m) :
    ∃ g : Fin m → Fin m → Bool,
      (commMatrix g).rank = (commMatrix f).rank ∧ detCommComplexity g = detCommComplexity f := by
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Fin m) by simpa)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Y ≤ Fintype.card (Fin m) by simpa)
  let a := Function.invFun l
  let b := Function.invFun e
  let g := fun i j => f (a i) (b j)
  have he : (fun x y => g (l x) (e y)) = f := by
    funext x y
    exact congrArg₂ f (Function.leftInverse_invFun l.injective x)
      (Function.leftInverse_invFun e.injective y)
  refine ⟨g,le_antisymm (rank_pullInputs f a b) ?_,
    le_antisymm ((computes_min f).pullInputs a b).cost_le ?_⟩
  · have h := rank_pullInputs g l e
    rwa [he] at h
  have h := ((computes_min g).pullInputs l e).cost_le
  rwa [he] at h

omit [Fintype X] [Fintype Y] in
theorem Witness.square (h : Witness f m (c+1)) :
    ∃ g : Fin m → Fin m → Bool, (commMatrix g).rank = (commMatrix f).rank ∧
      c < detCommComplexity g := by
  obtain ⟨A,B,ha,hb,he,hh⟩ := h
  rcases isEmpty_or_nonempty ↥A with hem|hem
  · exact ((show detCommComplexity (cut f A B) ≤ c from Computes.cost_le
      ⟨.leaf false,funext fun i => isEmptyElim i,Nat.zero_le _⟩).not_gt hh).elim
  rcases isEmpty_or_nonempty ↥B with hem'|hem'
  · exact ((show detCommComplexity (cut f A B) ≤ c from Computes.cost_le
      ⟨.leaf false,funext fun _ => funext fun i => isEmptyElim i,Nat.zero_le _⟩).not_gt hh).elim
  obtain ⟨g,hg,ht⟩ := replicate (cut f A B) (m := m) (by simpa) (by simpa)
  exact ⟨g,hg.trans he,hh.trans_eq ht.symm⟩

end LogRank.Subtable

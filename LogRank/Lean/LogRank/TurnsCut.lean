module

public import LogRank.TurnsBlocks
public import LogRank.TurnsDrop

/-! Hereditary row blocks can precede a reply or be folded into a first message. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture
variable [Fintype X] [Fintype Y] {l : List ℕ}

theorem cut (hr : (commMatrix f).rank ≤ r)
    (h : ∀ S : Finset X, S.Nonempty → ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      S.card ≤ 2^a*T.card ∧ Play l (fun y (i : ↥T) => f i y)) :
    Play ((a+height r)::l) f := by
  obtain ⟨I,_,u,p,q,hi,hp,hq⟩ :=
    blocks (P := fun T => Play l (fun y (i : ↥T) => f i y)) hr h
  exact lead hi p (fun i y x => f (q i x) y)
    (fun i => (hp i).2.pull id (q i)) (fun x y => congrFun (hq x) y)

theorem batch (hr : (commMatrix f).rank ≤ r)
    (h : ∀ S : Finset X, S.Nonempty → ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      S.card ≤ 2^a*T.card ∧ Play (b::l) (fun (i : ↥T) y => f i y)) :
    Play ((a+height r+b)::l) f := by
  obtain ⟨I,_,u,p,q,hi,hp,hq⟩ :=
    blocks (P := fun T => Play (b::l) (fun (i : ↥T) y => f i y)) hr h
  exact fuse hi p (fun i x y => f (q i x) y)
    (fun i => (hp i).2.pull (q i) id) (fun x y => congrFun (hq x) y)

end LogRank.Turns

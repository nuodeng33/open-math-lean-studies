module

public import LogRank.FrontierLevel

/-! The selected frontier forces a lower rank restriction with its exact loss in bits charged to that rank drop. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def Far (f : X → Y → Bool) (n d k : ℕ) :=
  ∃ T : Finset X, ∃ j c, (commMatrix (strip f T)).rank ≤ j ∧ j < k ∧
    Fits n k j c ∧ d < detCommComplexity (strip f T)+c

omit [Fintype X] [Fintype Y] in
theorem Hard.drop {x : Fin (2^n) → X} (hx : Hard f x d (cap n))
    (A : Finset (Fin (2^n))) (hp : Pay n k A.card (rowRank (commMatrix f) x A)) :
    Far f n d k := by
  obtain ⟨ha,hj,hk,c,hc,he,hh⟩ := hp
  obtain ⟨T,hT,hd⟩ := hx A c ha hj hc he
  exact ⟨T,_,c,hT,hk,hh,hd⟩

theorem down (hs : Savings f n) (hn : 0 < n)
    (hk : base n ≤ (commMatrix f).rank)
    (hx : ¬ WideChoice f (cap n) d) (hy : ¬ WideChoice (Function.swap f) (cap n) d) :
    Far f n d (commMatrix f).rank ∨ Far (Function.swap f) n d (commMatrix f).rank := by
  obtain ⟨b,hb,hu,hq⟩ := level hk (hs.small hn)
  obtain ⟨x,h₁⟩ := refusal hx n
  obtain ⟨y,h₂⟩ := refusal hy n
  obtain ⟨A,B,ha,hv⟩ := cross hs hb hu x y
  have he : rowRank (commMatrix (Function.swap f)) y B ≤ (commMatrix f).rank :=
    (rank_submatrix_le _ _ _).trans_eq (swap_rank f)
  exact (hq _ _ _ _ ((card_le_univ A).trans_eq (Fintype.card_fin _))
    ((card_le_univ B).trans_eq (Fintype.card_fin _)) ha (rank_submatrix_le _ _ _) he hv).imp
    (h₁.drop A) (h₂.drop B)

end LogRank.Frontier

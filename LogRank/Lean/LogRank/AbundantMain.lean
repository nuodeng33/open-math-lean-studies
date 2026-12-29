module

public import LogRank.AbundantSquare

/-! A single genuine restriction of the input supports the square-scale bounds in both directions for all budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype X] [Fintype Y]

theorem persistent (hr : (commMatrix f).rank ≤ r)
    (hd : Erasure.cost r c < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y)
      (s : ℕ) (S : Finset I) (T : Finset J),
      let g := fun i j => f (l i) (e j)
      c+1 < s ∧ s ≤ r ∧ (commMatrix g).rank ≤ s ∧ S.Nonempty ∧ T.Nonempty ∧
      ∀ A ⊆ S, ∀ B ⊆ T, ∀ q < c, S.card ≤ 2^q*A.card → T.card ≤ 2^q*B.card →
        Robust (block g A B) s (c-q) ∧ Robust (block (Function.swap g) B A) s (c-q) := by
  obtain ⟨I,J,_,_,l,e,s,S,T,hs,hc⟩ := Erasure.core hr hd
  refine ⟨I,J,‹_›,‹_›,l,e,s,S,T,hc.high,hs,hc.rank,hc.left.nonempty,hc.right.nonempty,?_⟩
  intro A ha B hb q hq hx hy
  exact ⟨robust hc ha hb hx hy hq,robust hc.swap hb ha hy hx hq⟩

end LogRank.Abundant

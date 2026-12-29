module

public import LogRank.ErasureHard

/-! An actual subtable of the original matrix works for all allowed restrictions, menus, erasures and probabilistic predictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

def Persistent (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (s c : ℕ) :=
  S.Nonempty ∧ T.Nonempty ∧
  ∀ (A : Finset X) (B : Finset Y), A ⊆ S → B ⊆ T →
    ∀ q < c, S.card ≤ 2^q*A.card → T.card ≤ 2^q*B.card →
    Obstacle (block f A B) s (c-q) ∧ Obstacle (block (Function.swap f) B A) s (c-q)

theorem persistent (hr : (commMatrix f).rank ≤ r) (hd : cost r c < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y)
      (s : ℕ) (S : Finset I) (T : Finset J),
      c+1 < s ∧ s ≤ r ∧ (commMatrix (fun i j => f (l i) (e j))).rank ≤ s ∧
      Persistent (fun i j => f (l i) (e j)) S T s c := by
  obtain ⟨I,J,_,_,l,e,s,S,T,hs,hc⟩ := core hr hd
  refine ⟨I,J,‹_›,‹_›,l,e,s,S,T,hc.high,hs,hc.rank,hc.left.nonempty,hc.right.nonempty,?_⟩
  intro A B ha hb q hq hx hy
  exact ⟨hc.obstacle ha hb hx hy hq,hc.swap.obstacle hb ha hy hx hq⟩

/-- A block certificate in one orientation. The point side and the label
side have separate size constraints. -/
def Offer (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (s c : ℕ) :=
  ∃ A ⊆ S, ∃ B ⊆ T, ∃ a q b z : ℕ,
    S.card ≤ 2^a*A.card ∧ T.card ≤ 2^q*B.card ∧ a+1 ≤ c ∧ q+(4*b+z) ≤ c ∧
    ∃ E : Matrix ↥A ↥B ℝ, s*nnz E ≤ b*(A.card*B.card) ∧ Few (block f A B) E s z

theorem Core.forbidden {S : Finset X} {T : Finset Y} (h : Core f s c S T) : ¬ Offer f S T s c := by
  rintro ⟨A,ha,B,hb,a,q,b,z,hx,hy,h₁,h₂,E,he,hp⟩
  exact h.few_impossible ha hb hx hy h₁ h₂ he hp

def Local (f : X → Y → Bool) (r c : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y) (s : ℕ) (S : Finset I) (T : Finset J),
    let g := fun i j => f (l i) (e j)
    S.Nonempty → T.Nonempty → c+1 < s → s ≤ r → (commMatrix g).rank ≤ s →
    Offer g S T s c ∨ Offer (Function.swap g) T S s c

theorem protocol (h : Local f r c) (hr : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ cost r c := by
  by_contra! hd
  obtain ⟨I,J,_,_,l,e,s,S,T,hs,hc⟩ := core hr hd
  exact (h l e s S T hc.left.nonempty hc.right.nonempty hc.high hs hc.rank).elim
    hc.forbidden hc.swap.forbidden

end LogRank.Erasure

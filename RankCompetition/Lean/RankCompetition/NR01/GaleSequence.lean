module

public import RankCompetition.NR01.GaleAdvance

/-!
A chain is a possible chronological list of 25 distinct supports.
The last position in a forbidden subsequence can already be detected
from that support, before its next transition is known.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

def edge (e : Table) (f : ℕ → ℕ) (i : ℕ) := e (f i) (f (i+1))

structure Chain (e : Table) (f : ℕ → ℕ) : Prop where
  low : ∀ i < 25, f i < 32
  distinct : Set.InjOn f (range 25 : Finset ℕ)
  future : ∀ (i k : ℕ), i+1 < k → k < 25 → ¬(edge e f i).contained.testBit (f k)
  avoid : ∀ (m a b i k : ℕ), m < 127 → a < b → b < i → i+1 < k → k < 25 →
    (edge e f a).first.testBit m → (edge e f b).second.testBit m →
    ((edge e f i).first.testBit m ∨ (e (f (i+1)) (f (i+1))).first.testBit m) →
    ¬(e (f k) (f k)).second.testBit m

structure Follows (e : Table) (f : ℕ → ℕ) (i : ℕ) (s : Node) : Prop where
  now : s.last = f i
  live : ∀ k, i < k → k < 25 → s.live.testBit (f k)
  first : ∀ m < 127, s.seen.testBit m → ∃ j, j < i ∧ (edge e f j).first.testBit m
  second : ∀ m < 127, s.twice.testBit m →
    ∃ a b, a < b ∧ b < i ∧ (edge e f a).first.testBit m ∧ (edge e f b).second.testBit m

namespace Follows

variable {i k : ℕ} {e : Table} {f : ℕ → ℕ} {s : Node}
  (h : Follows e f i s) (c : Chain e f)

include h c

theorem retained (hi : i+1 < k) (hk : k < 25) : Retain e s (f (i+1)) (f k) := by
  refine ⟨h.live _ (by omega) hk,?_,?_⟩
  · rw [h.now]
    exact c.future i k hi hk
  intro m hm hs he
  obtain ⟨a,b,hab,hb,ha,ht⟩ := h.second m hm hs
  rw [h.now] at he
  exact c.avoid m a b i k hm hab hb hi hk ha ht (.inl he)

theorem next (hi : i < 24) : Follows e f (i+1) (advance e s (board e s) (f (i+1))) := by
  have hj := c.low (i+1) (by omega)
  refine ⟨rfl,fun k h₁ h₂ => kept hj (c.low k h₂) (h.retained c h₁ h₂),?_,?_⟩
  · intro m hm hs
    simp only [advance,h.now,Nat.testBit_or,Bool.or_eq_true] at hs
    rcases hs with hs|hs
    · obtain ⟨j,hj,he⟩ := h.first m hm hs
      exact ⟨j,by omega,he⟩
    exact ⟨i,by omega,hs⟩
  intro m hm hs
  simp only [advance,h.now,Nat.testBit_or,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true] at hs
  rcases hs with hs|⟨hs,hw⟩
  · obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h.second _ hm hs
    exact ⟨a,b,ha,by omega,h₁,h₂⟩
  obtain ⟨a,ha,h₁⟩ := h.first m hm hs
  exact ⟨a,i,ha,by omega,h₁,hw⟩

theorem survives (hi : i < 24) : (room s (board e s) (23-i)).testBit (f (i+1)) := by
  let U := (Ico (i+2) 25).image f
  have he : U.card = 23-i := by
    unfold U
    rw [card_image_of_injOn, Nat.card_Ico]
    · omega
    intro x hx y hy
    exact c.distinct (mem_range.mpr (mem_Ico.mp hx).2) (mem_range.mpr (mem_Ico.mp hy).2)
  rw [← he]
  apply room_at (c.low _ (by omega)) (h.live _ (by omega) (by omega))
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    exact c.low _ (mem_Ico.mp hl).2
  intro k hk
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
  exact h.retained c (mem_Ico.mp hl).1 (mem_Ico.mp hl).2

end Follows

end RankCompetition.NR01.Gale

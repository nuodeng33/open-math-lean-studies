module

public import RankCompetition.NR01.GaleEightPool

/-! Every prefix of the selected length survives the live-index and
alternation tests. The unused portion of the prefix witnesses the count
required at the next step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

namespace Path

variable {e : Table} {f : ℕ → ℕ} {s : Node} {i k d t v : ℕ}

structure Route (e : Table) (t : ℕ) (f : ℕ → ℕ) : Prop where
  low : ∀ i ≤ t, f i < 32
  distinct : ∀ i ≤ t, ∀ j ≤ t, f i = f j → i = j
  future : ∀ i k, i+1 < k → k ≤ t → ¬(edge e f i).contained.testBit (f k)
  avoid : ∀ r a b i k, r < 127 → a < b → b < i → i+1 < k → k ≤ t →
    (edge e f a).first.testBit r → (edge e f b).second.testBit r →
    (edge e f i).first.testBit r → ¬(e (f k) (f k)).second.testBit r

structure Stage (e : Table) (t : ℕ) (f : ℕ → ℕ) (i : ℕ) (s : Node) : Prop where
  now : s.last = f i
  live : ∀ k, i < k → k ≤ t → s.live.testBit (f k)
  first : ∀ r < 127, s.seen.testBit r → ∃ j < i, (edge e f j).first.testBit r
  second : ∀ r < 127, s.twice.testBit r →
    ∃ a b, a < b ∧ b < i ∧ (edge e f a).first.testBit r ∧ (edge e f b).second.testBit r

variable (c : Route e t f)

include c in
theorem starts (h : ∀ i ≤ t, f 0 ≤ f i ∧ f i < v) :
    f 0 < v-t ∧ Stage e t f 0 (beginAt v (f 0)) := by
  have hh : (range (t+1)).image f ⊆ Ico (f 0) v := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr (h _ (Nat.le_of_lt_succ (mem_range.mp hj)))
  have he := card_le_card hh
  have hinj : Set.InjOn f (range (t+1) : Finset ℕ) := by
    intro i hi j hj
    exact c.distinct _ (Nat.le_of_lt_succ (mem_range.mp hi)) _
      (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [card_image_of_injOn hinj,card_range,Nat.card_Ico] at he
  refine ⟨by omega,rfl,?_,?_,?_⟩
  · intro k hk hk'
    exact high_bit (lt_of_le_of_ne (h k hk').1
      (fun hw => hk.ne (c.distinct 0 (Nat.zero_le _) k hk' hw))) (h k hk').2
  · simp [beginAt]
  simp [beginAt]

variable (u : Stage e t f i s)

include c u

theorem retain (hi : i+1 < k) (hk : k ≤ t) : Retain e s (f (i+1)) (f k) := by
  refine ⟨u.live k (by omega) hk,?_,?_⟩
  · rw [u.now]
    exact c.future i k hi hk
  intro r hr hs he
  obtain ⟨a,b,hab,hb,ha,ht⟩ := u.second r hr hs
  rw [u.now] at he
  exact c.avoid r a b i k hr hab hb hi hk ha ht he

theorem next : Stage e t f (i+1) (onward e s (f (i+1))) := by
  refine ⟨rfl,fun k hk hk' => kept_index (c.low k hk') (retain c u hk hk'),?_,?_⟩
  · intro r hr hs
    simp only [onward,u.now,Nat.testBit_or,Bool.or_eq_true] at hs
    rcases hs with hs|hs
    · obtain ⟨j,hj,he⟩ := u.first r hr hs
      exact ⟨j,by omega,he⟩
    exact ⟨i,by omega,hs⟩
  intro r hr hs
  simp only [onward,u.now,Nat.testBit_or,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true] at hs
  rcases hs with hs|⟨hs,hw⟩
  · obtain ⟨a,b,ha,hb,h₁,h₂⟩ := u.second _ hr hs
    exact ⟨a,b,ha,by omega,h₁,h₂⟩
  obtain ⟨a,ha,h₁⟩ := u.first r hr hs
  exact ⟨a,i,ha,by omega,h₁,hw⟩

theorem room (hd : d+1+i = t) :
    d ≤ remaining e s (f (i+1)) % (2^160-1) := by
  let U := (Ico (i+2) (t+1)).image f
  have he : U.card = d := by
    unfold U
    rw [card_image_of_injOn, Nat.card_Ico]
    · omega
    intro j hj k hk
    exact c.distinct j (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
      k (Nat.le_of_lt_succ (mem_Ico.mp hk).2)
  rw [← he]
  apply enough_remaining
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    exact c.low _ (Nat.le_of_lt_succ (mem_Ico.mp hl).2)
  intro k hk
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
  exact retain c u (mem_Ico.mp hl).1 (Nat.le_of_lt_succ (mem_Ico.mp hl).2)

end Path

end RankCompetition.NR01.Gale.Small

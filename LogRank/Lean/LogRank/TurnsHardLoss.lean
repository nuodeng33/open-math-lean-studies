module

public import LogRank.TurnsHardFamily

/-! A width obstruction also bounds the total communication of every
eligible list, including lists with fewer than the specified number of turns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open LogRankConjecture
variable {X Y : Type} {k N w : ℕ} {l : List ℕ} {f : X → Y → Bool}

theorem message_le_sum (h : w ∈ l) : w ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|ht
    · exact Nat.le_add_right _ _
    exact (ih ht).trans (Nat.le_add_left _ _)

theorem Resistant.cost [Fintype X] [Fintype Y] [Nonempty Y] (h : Resistant f k N)
    (hn : 12 < N) (hl : l.length ≤ k) (hp : Play l f) :
    ∃ w ∈ l, N ≤ 4*(w+2) ∧ w ≤ l.sum := by
  by_contra! he
  exact h.exclude_short hn hl (fun w hw => lt_of_not_ge
    (fun ht => (he w hw ht).not_ge (message_le_sum hw))) hp

/-- Fix the table before choosing the list of widths. -/
theorem hard_exact (k : ℕ) (hn : 12 < N) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank = N^k ∧ detCommComplexity f ≤ k*height N+2 ∧
      Play (List.replicate k (height N) ++ [1]) (Function.swap f) ∧
      ∀ l : List ℕ, l.length ≤ k → Play l f → ∃ w ∈ l, N ≤ 4*(w+2) ∧ w ≤ l.sum := by
  obtain ⟨X,Y,_,_,_,_,f,hr,_,hc,hp,h⟩ := hard_family k (by omega : 0 < N)
  exact ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,hr,hc.cost_le,hp,
    fun _ hl => h.cost hn hl⟩

theorem hard (hk : 1 ≤ k) (hN : 8*(w+2) ≤ N) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ N^k ∧ detCommComplexity f ≤ k*(height N+2) ∧
      ∀ l : List ℕ, l.length = k → (∀ i ∈ l, i ≤ w) → ¬ Play l f := by
  obtain ⟨X,Y,_,_,_,_,f,hr,hc,_,h⟩ := hard_exact k (by omega : 12 < N)
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,hr.le,
    by rw [Nat.mul_add]; omega,?_⟩
  intro l hl hw hp
  obtain ⟨i,hi,hN',_⟩ := h l hl.le hp
  have := hw i hi
  omega

end LogRank.Turns

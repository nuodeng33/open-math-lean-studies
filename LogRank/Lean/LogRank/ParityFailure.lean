module

public import LogRank.ParityMeter

/-! Counterexamples to grid prices below log base two of three. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open LogRankConjecture

theorem defeats {p v : ℕ} (hp : 2^p < 3^v) (A N : ℕ) :
    ∃ (X Y : Type) (_i : Fintype X) (_j : Fintype Y) (f : X → Y → Bool) (t : ℕ),
      Nonempty X ∧ Nonempty Y ∧ Even t ∧ N < t ∧ t ≤ (commMatrix f).rank ∧
      A * H f ^ p < (detCommComplexity f)^v ∧
      ∀ k : ℕ, k^v ≤ A * H f ^ p → (2:ℝ)^(k*t) * moment f t < 1 := by
  obtain ⟨m,_,hm⟩ := side_dominates hp A
  let n := max N m
  have ht : N < side n := by
    have hs : 2*(n+1) ≤ side n := Nat.le_mul_of_pos_left _ (by positivity)
    have : N ≤ n := le_max_left _ _
    omega
  let _ : Nonempty (Fin (letters n)) := ⟨⟨0,letters_pos n⟩⟩
  exact ⟨Word n (letters n),Label n (letters n),inferInstance,inferInstance,table n,side n,
    inferInstance,inferInstance,side_even n,ht,(panel_ranks n).1,win_at (hm n (le_max_right _ _))⟩

end LogRank.ParityGrid

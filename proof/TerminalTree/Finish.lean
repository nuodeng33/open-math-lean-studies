module

public import TerminalTree.Build

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {x : A → ℕ} {n r start stop f m u slots : ℕ}
  {fees g : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop} {w : ℝ}

/-- The bottom pool is the widest. Two additional top pools
require distinct parents and culminate in m terminal entries. -/
theorem finish (plan : Timeline fees start stop f slots g)
    (game : Branches n r fees initial states) (end' : stop ≤ n)
    (src : ∀ a, x a ∈ initial start) (ww : 1 ≤ w)
    (d : ℕ) (init : Start x f (16^(d+2)*m)) (live : 0 < m) (few : f ≤ m)
    (size : gates (d+2) m ≤ slots) (eco : Economy d (16*(16*m)) u w) :
    ∃ (Ω S : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (_ : Fintype S) (_ : Nonempty S)
      (X : Ω → Fin m → ℕ) (Y : S → ℕ),
      Stage states stop X ∧ Reference x (d+1) Y ∧ Compared u w (comparison d) Y X := by
  rw [gates,gates] at size
  rw [←scale,←scale] at init
  have old := build plan game end' src ww d init (by omega) (by omega) (by omega) eco
  refine plan.finish game end' old (by omega) (by omega) size
    (accept true (by omega) (by omega)) (accept true live few) (depthCost_pos _) ?_
  unfold comparison
  exact le_of_eq (by ring)

end
end MultiplicationBudget.TerminalTree

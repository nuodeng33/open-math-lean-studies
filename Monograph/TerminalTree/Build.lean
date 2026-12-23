module

public import TerminalTree.Width

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {x : A → ℕ} {n r start stop f m u slots : ℕ}
  {fees g : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop} {w : ℝ}

theorem build (plan : Timeline fees start stop f slots g) (game : Branches n r fees initial states)
    (end' : stop ≤ n) (src : ∀ a, x a ∈ initial start) (ww : 1 ≤ w)
    (d : ℕ) (init : Start x f (16^d*m)) (live : 0 < m) (few : f ≤ m)
    (size : gates d m ≤ slots) (eco : Economy d m u w) :
    Viable states x (d+1) (g (gates d m)) m u w (depthCost d) := by
  induction d generalizing m u with
  | zero =>
    simp only [pow_zero,one_mul] at init
    exact first plan game end' size init src u w
  | succ d ih =>
    rw [gates] at size ⊢
    rw [←scale] at init
    have old := ih init (by omega) (by omega) (by omega) eco.previous
    refine plan.next game end' old (by omega) size (accept false live few)
      (depthCost_pos _) ww le_rfl ?_
    have b := pow_le_pow_left₀ (zero_le_one.trans (overhead_ge w u (16*m))) (eco.overhead live) 2
    exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*depthCost d ^2)).trans_eq
      (by rw [depthCost];ring)

end
end MultiplicationBudget.TerminalTree

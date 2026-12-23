module

public import Pools.Avoidance

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open Specialization

/-- A finite certificate for a sequence of ordinary pools. Parameters
after w are depth, number of gates used, width, test arity and cost. -/
inductive Chain (slots f : ℕ) (p w : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ → Prop where
  | first {m u : ℕ} {b : ℝ} (le : m ≤ slots) (room : Room false m f p b) :
      Chain slots f p w 1 m m u b
  | next {d i m u j v : ℕ} {c b C : ℝ} (old : Chain slots f p w d i m u c)
      (live : 0 < m) (le : i+j ≤ slots) (room : Room false j f (1/(m:ℝ)) b)
      (cw : 1 ≤ c) (arity : 2*v ≤ u) (loss : b*c^2*overhead w v m^2 ≤ C) :
      Chain slots f p w (d+1) (i+j) j v C

variable {A : Type} [Fintype A] [Nonempty A] {d n r start stop f slots i j k m u v : ℕ}
  {g fees : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {x : A → ℕ} {p b w c C : ℝ}

theorem Chain.run (h : Timeline fees start stop f slots g)
    (game : Branches n r fees initial states) (end' : stop ≤ n) (ww : 1 ≤ w)
    (src : ∀ a, x a ∈ initial start) (cap : ∀ a, atom x a ≤ p)
    (chain : Chain slots f p w d i m u c) : Viable states x d (g i) m u w c := by
  induction chain with
  | first le room => exact h.first game end' le room src cap _ _
  | next _ live le room cw arity loss ih =>
    exact h.next game end' ih live le room cw ww arity loss

theorem Chain.more (h : Chain slots f p w d i m u c) (le : slots ≤ k) :
    Chain k f p w d i m u c := by
  induction h with
  | first size room => exact .first (size.trans le) room
  | next _ live size room cw arity loss ih =>
    exact .next ih live (size.trans le) room cw arity loss

end
end MultiplicationBudget.Pools

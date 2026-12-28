module

public import TerminalTree.Finish

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {x : A → ℕ} {n r start stop f m u slots : ℕ}
  {fees g : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop} {w : ℝ}
variable {a d h k l t e : ℕ} {ρ p b : ℝ}

theorem required (game : Branches (k+l) r fees initial states) (le : t ≤ k)
    (plan : Timeline fees start k f slots g) (src : ∀ i, x i ∈ initial start)
    (initialMass : light x f) (pp : 0 ≤ p) (pairs : ∀ v, atom (doubled x) v ≤ p)
    (small : (16^(d+2)*m:ℕ)*p ≤ 1/4) (cap : ∀ v, atom (samples x (2^(d+1))) v ≤ ρ)
    (few : f ≤ m) (size : 2*(16^(d+2)*m) ≤ slots) (eco : Economy d (16*(16*m)) u w)
    (ready : TerminalTests.Ready n r h m u ρ b w (comparison d))
    (enough : 2*a ≤ m) (room : 2048*h^4*(3*h^2) ≤ a)
    (reserve : (k+2)*a+e ≤ (k+2)*(2*l+1))
    (budget : CutRanks.totalCost (k+l) ≤ r+(∑ j ∈ range t, fees j)+e) :
    a^2 ≤ 17*e := by
  have count := (Nat.le_add_right _ m).trans ((gate_bound (d+2) m).trans size)
  obtain ⟨Ω,S,_,_,_,_,X,Y,stage,ref,cmp⟩ := finish plan game (by omega) src ready.ww d
    (from_atoms initialMass pairs pp small) ready.live few count eco
  exact ready.necessary cmp (fun v => (ref.atoms v).trans_le (cap v)) stage enough room
    game le reserve budget

/-- A rolling construction can supply a reachable prefix different
from the unmodified prefix. Only the designated initial set changes. -/
theorem rebase (game : Branches n r fees initial states) {D : Finset ℕ}
    (hit : states start D) :
    Branches n r fees (Function.update initial start D) states := by
  refine ⟨?_,game.card,game.extend,game.choose,game.cut⟩
  intro i le
  by_cases eq : i = start
  · subst i
    rwa [Function.update_self]
  rw [Function.update_of_ne eq]
  exact game.original i le

theorem obstruction (game : Branches (k+l) r fees initial states) (le : t ≤ k)
    (atCut : start ≤ k) {U : Finset ℕ}
    (plan : ∀ j ∈ U, start ≤ j ∧ j < k ∧ fees j ≤ f)
    (src : Ready states start x)
    (initialMass : light x f) (pp : 0 ≤ p) (pairs : ∀ v, atom (doubled x) v ≤ p)
    (small : (16^(d+2)*m:ℕ)*p ≤ 1/4) (cap : ∀ v, atom (samples x (2^(d+1))) v ≤ ρ)
    (few : f ≤ m) (size : 2*(16^(d+2)*m) ≤ U.card) (eco : Economy d (16*(16*m)) u w)
    (ready : TerminalTests.Ready n r h m u ρ b w (comparison d))
    (enough : 2*a ≤ m) (room : 2048*h^4*(3*h^2) ≤ a)
    (reserve : (k+2)*a+e ≤ (k+2)*(2*l+1))
    (budget : CutRanks.totalCost (k+l) ≤ r+(∑ j ∈ range t, fees j)+e)
    (excess : 17*e < a^2) : False := by
  obtain ⟨g,path⟩ := timeline atCut plan
  obtain ⟨D,hit,mem⟩ := src
  have origin : ∀ i, x i ∈ Function.update initial start D start := by
    rw [Function.update_self];exact mem
  exact excess.not_ge (required (rebase game hit) le path origin initialMass pp pairs small cap few size eco
    ready enough room reserve budget)

end
end MultiplicationBudget.TerminalTree

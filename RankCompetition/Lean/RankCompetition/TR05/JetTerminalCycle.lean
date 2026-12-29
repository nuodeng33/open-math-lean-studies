module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card

/-!
Data for three blocks with two distinct observations of each block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Terminal

variable {I : Type} {a b r : ℕ}

/-- Three cyclically ordered rows. Each has one block. -/
structure Cycle (I : Type) where
  n : I → ℕ
  f : Equiv.Perm I
  distinct : ∀ i, f i ≠ i
  complete : ∀ i j, j=i ∨ j=f i ∨ j=f (f i)

namespace Cycle
variable (D : Cycle I)

def last (i : I) := D.f (D.f i)
def excess (a : ℕ) (i : I) := D.n i - (a-D.n (D.f i))
def width (a : ℕ) (i : I) := min (a-D.n (D.f i)) (a-D.n (D.last i))
def room (b : ℕ) (i : I) := b-D.n (D.f i)-D.n (D.last i)

structure Valid [Fintype I] (a b r : ℕ) : Prop where
  card : Fintype.card I = 3
  count : ∑ i, D.n i = r
  fewer : 3 < r
  pos : ∀ i, 0 < D.n i
  small : ∀ i, D.n i < a
  lower : ∀ i, a ≤ D.n i + D.n (D.f i)
  upper : ∀ i, D.n i + D.n (D.f i) ≤ b
  plain : ∀ i, D.excess a i = 0 → D.n i ≤ (a-D.n (D.last i)) * D.room b i
  moved : ∀ i, 0 < D.excess a i →
    D.excess a i < D.width a i ∧ D.n i * D.excess a i + 1 ≤ D.width a i * D.room b i
  skip : ∀ i, D.last i ≠ i
  loop : ∀ i, D.f (D.last i) = i

end Cycle

end RankCompetition.TR05.Jet.Terminal

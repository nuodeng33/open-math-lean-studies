module

public import RankCompetition.TR05.JetTerminalPairs

/-!
The observed columns left after the primary observations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
/-- The two cells are on the same diagonal whenever the second term occurs. -/
def residual (z : Seed A B) (N m s : ℕ) : Grid A B :=
  lastCell z (N-1-m) (N-1-s) -
    if m+s<N then lastCell z (N-1) (N-1-(m+s)) else 0

def piece (z : Seed A B) (N : ℕ) (d : Fin (u-1) → ℕ) : Index N u → Grid A B
  | none => lastCell z (N-1) 0
  | some (none,s) => line z (N-1-s.val)
  | some (some l,s) => residual z N (d l) s.val

def Display (z : Seed A B) (N : ℕ) (X : Fin k → A) (Y : Fin L → B)
    (G : ℕ → Fin k → ℝ) (b : Fin L → ℕ) : Prop :=
  (∀ m < N, ∀ i, dx z m (X i) = G m i) ∧
  (∀ m < N, ∀ j, dy z m (Y j) = if N-1-m=b j then 1 else 0)

end Terminal

end RankCompetition.TR05.Jet

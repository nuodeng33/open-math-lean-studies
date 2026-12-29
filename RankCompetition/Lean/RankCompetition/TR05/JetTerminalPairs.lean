module

public import RankCompetition.TR05.JetTerminalData
public import RankCompetition.TR05.JetCircuitLift

/-!
The two observations of an opposite pair of derivative columns.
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
variable {V : Type} [AddCommGroup V]

def before (x : ℕ → V) (i : ℕ) := ∑ j ∈ range i, x j

def upto (x : ℕ → V) (i : ℕ) := before x (i+1)

theorem start (x : ℕ → V) : before x 0 = 0 := by simp [before]

theorem before_step (x : ℕ → V) (i : ℕ) :
    before x (i+1) = before x i + x i := sum_range_succ _ _

theorem upto_zero (x : ℕ → V) : upto x 0 = x 0 := by simp [upto,before]

theorem upto_succ (x : ℕ → V) (i : ℕ) :
    upto x (i+1) = upto x i + x (i+1) := before_step _ _

/-- A common label is read in all primary rows and once in the final row. -/
def rawCell (z : Seed A B) (i j : ℕ) : Grid A B := outer (dx z i) (dy z j)

def mainCell (z : Seed A B) (i j : ℕ) : Grid A B := outer (upto (dx z) i) (upto (dy z) j)

def lastCell (z : Seed A B) : ℕ → ℕ → Grid A B
  | 0,j => rawCell z 0 j
  | i+1,0 => rawCell z (i+1) 0
  | i+1,j+1 => rawCell z (i+1) (j+1) + lastCell z i j

def joint (z : Seed A B) (i j : ℕ) := (mainCell z i j,lastCell z i j)

def motion (z : Seed A B) (i j : ℕ) : Grid A B × Grid A B :=
  (outer (dx z i) (before (upto (dy z)) j) - outer (before (upto (dx z)) i) (dy z j),
    outer (dx z i) (before (dy z) j) - outer (before (dx z) i) (dy z j))

/-- Vary the left and right coefficients in opposite directions at the same source.
The data in this space will have no contribution at the source row. -/
structure PairMoves (N : ℕ) (z : Seed A B)
    (R : Submodule ℝ (Grid A B × Grid A B)) : Prop where
  left : ∀ i < N, (line z i,0) ∈ R
  right : ∀ i < N, (0,line z i) ∈ R
  coupled : ∀ i j, i < N → j < N → motion z i j ∈ R

end Terminal

end RankCompetition.TR05.Jet

import Mathlib.Algebra.Module.End
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace DefectStep

/-- Index by actual cohomological degree minus complex dimension. -/
structure Graded where
  V : Type
  [grp : AddCommGroup V]
  [modul : Module ℚ V]
  H : ℤ → Submodule ℚ V
  A : ℤ → Submodule ℚ V
  L : Module.End ℚ V
  inside (j : ℤ) : A j ≤ H j
  shift (j : ℤ) (x : V) : x ∈ A j → L x ∈ A (j + 2)

attribute [instance] Graded.grp Graded.modul

namespace Graded

def OneStep (X : Graded) (j : ℕ) : Prop :=
  ∀ y ∈ X.A (j : ℤ), X.L y = 0 →
    ∃ x ∈ X.A ((j : ℤ) - 2), X.L x = y

def Top (X : Graded) (j : ℕ) : Prop :=
  ∀ y ∈ X.A (j : ℤ), X.L y = 0 →
    ∃ x ∈ X.A (-(j : ℤ)), (X.L ^ j) x = y

def Hard (X : Graded) (j : ℕ) : Prop :=
  ∀ y ∈ X.A (j : ℤ), ∃ x ∈ X.A (-(j : ℤ)), (X.L ^ j) x = y

end Graded

/-- The smooth polarised variety, the centre of codimension two,
and the maps on the two components of the resolved special fibre. -/
structure Model where
  X : Graded
  R : Graded
  pull : X.V →ₗ[ℚ] R.V
  push : R.V →ₗ[ℚ] X.V
  edge : Module.End ℚ R.V
  weight : ℚ
  nonzero : weight ≠ 0

namespace Model

def cross (M : Model) (x z : M.X.V) (c : M.R.V) :
    M.X.V × M.X.V × M.R.V :=
  let y := M.X.L (x - z) - M.push c
  (-y, y, -(M.pull (x - z) - M.edge c))

def InBetti (M : Model) (j : ℕ) (o : M.X.V × M.X.V × M.R.V) : Prop :=
  ∃ x ∈ M.X.H ((j : ℤ) - 2), ∃ z ∈ M.X.H ((j : ℤ) - 2),
    ∃ c ∈ M.R.H ((j : ℤ) - 2), M.cross x z c = o

def InAlgebraic (M : Model) (j : ℕ) (o : M.X.V × M.X.V × M.R.V) : Prop :=
  ∃ x ∈ M.X.A ((j : ℤ) - 2), ∃ z ∈ M.X.A ((j : ℤ) - 2),
    ∃ c ∈ M.R.A ((j : ℤ) - 2), M.cross x z c = o

def Vanish (M : Model) (j : ℕ) : Prop :=
  ∀ y ∈ M.X.A (j : ℤ), M.X.L y = 0 → M.InBetti j (-y,y,0) → M.InAlgebraic j (-y,y,0)

def Full (M : Model) (j : ℕ) : Prop :=
  ∀ y ∈ M.X.A (j : ℤ), ∀ z ∈ M.X.A (j : ℤ), ∀ w ∈ M.R.A (j : ℤ),
    M.InBetti j (y,z,w) → M.InAlgebraic j (y,z,w)

structure Geometry (M : Model) (j : ℕ) : Prop where
  onto : ∀ y ∈ M.X.H (j : ℤ), ∃ x ∈ M.X.H ((j : ℤ) - 2), M.X.L x = y
  pullDegree : ∀ x ∈ M.X.H ((j : ℤ) - 2), M.pull x ∈ M.R.H (j : ℤ)
  pushInj : ∀ z ∈ M.R.H (j : ℤ), M.push z = 0 → z = 0
  norm : ∀ x, M.push (M.pull x) = M.weight • M.X.L (M.X.L x)
  spread : ∀ c ∈ M.R.A ((j : ℤ) - 2), ∃ a ∈ M.X.A ((j : ℤ) - 4),
    M.push c = M.weight • M.X.L (M.X.L a)

end Model
end DefectStep

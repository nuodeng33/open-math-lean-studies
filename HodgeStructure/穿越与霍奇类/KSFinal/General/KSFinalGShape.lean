import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}


/-- The two positive axes are distinct from both negative blocks. -/
abbrev Axis (m r : ℕ) := Option (Option (Fin m ⊕ Fin r))
abbrev Mat (m r : ℕ) (K : Type*) := Matrix (Axis m r) (Axis m r) K

def a : Axis m r := none
def b : Axis m r := some none
def c (i : Fin m) : Axis m r := some (some (.inl i))
def e (j : Fin r) : Axis m r := some (some (.inr j))

structure Shape (m r : ℕ) where
  lo : r ≤ m
  hi : m ≤ r + 1
  p : Fin m → ℚ
  q : Fin r → ℚ
  hp : ∀ i, 0 < p i
  hq : ∀ j, 0 < q j

theorem cardinality (m r : ℕ) :
    Fintype.card (Axis m r) = m+r+2 := by
  simp [Axis]

theorem cases_axis (i : Axis m r) :
    i=a ∨ i=b ∨ (∃ j, i=c j) ∨ ∃ j, i=e j := by
  rcases i with _|(_|x)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  rcases x with y|z
  · exact Or.inr (Or.inr (Or.inl ⟨y,rfl⟩))
  exact Or.inr (Or.inr (Or.inr ⟨z,rfl⟩))

namespace Shape
variable (s : Shape m r)

def w : Axis m r → ℚ
  | none => 1
  | some none => 1
  | some (some (.inl i)) => -(s.p i)
  | some (some (.inr j)) => -(s.q j)

theorem w_a : s.w a = 1 := rfl
theorem w_b : s.w b = 1 := rfl
theorem w_c (i : Fin m) : s.w (c i) = -s.p i := rfl
theorem w_e (i : Fin r) : s.w (e i) = -s.q i := rfl

theorem w_ne (i : Axis m r) : s.w i ≠0 := by
  rcases cases_axis i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact one_ne_zero
  · exact one_ne_zero
  · exact neg_ne_zero.mpr (s.hp j).ne'
  · exact neg_ne_zero.mpr (s.hq j).ne'

def rot (i j : Axis m r) : Mat m r ℚ :=
  Matrix.single i j (s.w j) - Matrix.single j i (s.w i)

theorem rot_flip (i j : Axis m r) : s.rot i j = -s.rot j i := (neg_sub _ _).symm

theorem rot_self (i : Axis m r) : s.rot i i = 0 := sub_self _

end Shape

end Standard
end
end KSFinal

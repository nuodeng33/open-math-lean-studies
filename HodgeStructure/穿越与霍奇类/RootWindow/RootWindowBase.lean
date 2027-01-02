import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace RootWindow
open Finset
open scoped Classical

variable {R : Type*} [CommRing R]

def prod3 (s t m n : R) : R × R × R := (s*m, s*n+t*m, t*n)

def delta (v : R × R × R) : R := v.2.1^2 - 4*v.1*v.2.2

def root (s t m n : R) : R := s*n-t*m

theorem factor (s t m n : R) :
    delta (prod3 s t m n) = (root s t m n)^2 := by
  unfold delta prod3 root
  dsimp
  ring

theorem reverse (s t m n : R) :
    root m n s t = -(root s t m n) := by
  unfold root
  ring

end RootWindow

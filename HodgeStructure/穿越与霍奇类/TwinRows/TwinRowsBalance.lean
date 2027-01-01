import TwinRowsBijection
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.BigOperators

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    [Fintype I] [Fintype P] (blk : P → J) (x : P → H) (v : I → H)

noncomputable def fibre {P J : Type*} [Fintype P] (c : P → J) (j : J) : Finset P :=
  univ.filter fun i => c i = j

@[simp] theorem in_fibre (p : P) (j : J) : p ∈ fibre blk j ↔ blk p = j := by
  simp [fibre]

structure Sample (v : I → H) (x : P → H) where
  pos : I × Bool → P
  coeff : I × Bool → K
  nz : ∀ p, coeff p ≠ 0
  val : ∀ p, x (pos p) = coeff p • v p.1
  diff : ∀ i, pos (i,true) ≠ pos (i,false)

def cancels : Prop := ∀ j, ∑ p ∈ fibre blk j, x p = 0

end TwinRows

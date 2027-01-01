import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]

open scoped Classical

/-- Coordinates in the fixed order v₋, v₊, evaluated on two adjacent
graded pieces. No Lie bracket identity on H is assumed. -/
noncomputable def lower (f : H →ₗ[K] H) (i j : I) (x : H × H) :=
  (f x.1 + (if i = j then x.2 else 0),f x.2)

def upper (f : H →ₗ[K] H) (x : H × H) := (f x.1,x.1 + f x.2)

structure System (K H I : Type*) [Field K] [AddCommGroup H] [Module K H] where
  lo : I → Submodule K (H × H)
  hi : I → Submodule K (H × H)
  L : I → H →ₗ[K] H
  R : I → H →ₗ[K] H
  vanish : ∀ i j b, b ∈ lo i → lower (L j) i j b = 0
  step : ∀ i b, b ∈ lo i → upper (R i) b ∈ hi i
  stop : ∀ i b, b ∈ hi i → upper (R i) b = 0

variable (s : System K H I)
def reading (i : I) := (s.lo i).map (LinearMap.fst K H H)
theorem seen (i : I) (h : H) : h ∈ reading s i ↔ ∃ g, (h,g) ∈ s.lo i := by
  constructor
  · rintro ⟨⟨u,v⟩,he,rfl⟩
    exact ⟨v,he⟩
  · rintro ⟨v,hv⟩
    exact ⟨(h,v),hv,rfl⟩
end EllipticGate

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

namespace FibreSlope
open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}

noncomputable def tilt (Q : W →ₗ[ℚ] V) (r : W →ₗ[ℚ] A) (t : ℚ) : W →ₗ[ℚ] V :=
  Q + t • (A.subtype.comp r)

def Solves (Q : W →ₗ[ℚ] V) (r : W →ₗ[ℚ] A) (t : ℚ) (x : V) : Prop :=
  x ∈ LinearMap.range (tilt Q r t)

theorem tilt_eval (Q : W →ₗ[ℚ] V) (r : W →ₗ[ℚ] A) (t : ℚ) (z : W) :
    tilt Q r t z = Q z + t • (r z : V) := rfl

theorem shift (Q : W →ₗ[ℚ] V) (r : W →ₗ[ℚ] A) (s t : ℚ) (z : W) :
    tilt Q r s z = tilt Q r t z + (s - t) • (r z : V) := by
  rw [tilt_eval, tilt_eval, sub_smul]
  abel

theorem inside (Q : W →ₗ[ℚ] V) (r : W →ₗ[ℚ] A) (t : ℚ) (z : W) :
    tilt Q r t z ∈ A ↔ Q z ∈ A := by
  rw [tilt_eval]
  exact A.add_mem_iff_left (A.smul_mem t (r z).property)

end FibreSlope

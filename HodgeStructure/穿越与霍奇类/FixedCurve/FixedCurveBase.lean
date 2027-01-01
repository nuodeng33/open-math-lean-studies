import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Tactic.Module

namespace FixedCurve

structure Lines (S V : Type*) [AddCommGroup S] [Module ℚ S]
    [AddCommGroup V] [Module ℚ V] where
  a : S →ₗ[ℚ] V
  b : S →ₗ[ℚ] V
  t : V →ₗ[ℚ] S
  u : V →ₗ[ℚ] S
  ta : ∀ x, t (a x) = -x
  tb : ∀ x, t (b x) = x
  ua : ∀ x, u (a x) = x
  ub : ∀ x, u (b x) = -x

structure Diagonal (A S : Type*) [AddCommGroup A] [Module ℚ A]
    [AddCommGroup S] [Module ℚ S] where
  d : A →ₗ[ℚ] S
  l : A →ₗ[ℚ] S
  r : A →ₗ[ℚ] S
  t : S →ₗ[ℚ] A
  u : S →ₗ[ℚ] A
  v : S →ₗ[ℚ] A
  td : ∀ x, t (d x) = 0
  tl : ∀ x, t (l x) = x
  tr : ∀ x, t (r x) = x
  ud : ∀ x, u (d x) = x
  ul : ∀ x, u (l x) = 0
  ur : ∀ x, u (r x) = x
  vd : ∀ x, v (d x) = x
  vl : ∀ x, v (l x) = x
  vr : ∀ x, v (r x) = 0

end FixedCurve

module

public import TensorFrontiers.TR19.Small.Skew.Lagrangian
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! An odd-dimensional invariant Lagrangian gives an eigenvector over a real closed field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module LinearMap

namespace TensorFrontiers.TR19.Small.Skew

variable {K V : Type*} [Field K] [IsRealClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem real_eigenvector (T : Module.End K V) (hd : Odd (finrank K V)) :
    ∃ μ : K, ∃ x : V, x ≠ 0 ∧ T x = μ • x := by
  have ho : Odd (LinearMap.charpoly T).natDegree := by
    rwa [LinearMap.charpoly_natDegree]
  obtain ⟨μ,hμ⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  obtain ⟨x,hx⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr hμ).exists_hasEigenvector
  exact ⟨μ,x,hx.2,hx.apply_eq_smul⟩

/-- A self-adjoint operator for a nondegenerate skew form has a real eigenvector
when the ambient dimension is two modulo four. -/
theorem skew_eigenvector [NeZero (2 : K)]
    {A : LinearMap.BilinForm K V} {T : Module.End K V}
    (hd : finrank K V % 4 = 2) (ha : ∀ x y, A x y = -A y x)
    (hn : A.Nondegenerate) (ht : ∀ x y, A (T x) y = A x (T y)) :
    ∃ μ : K, ∃ x : V, x ≠ 0 ∧ T x = μ • x := by
  obtain ⟨W, hw, he⟩ := half_dimension ha hn ht
  have ho : Odd (finrank K W) := by
    refine ⟨finrank K W / 2, ?_⟩
    omega
  let f : Module.End K W := T.restrict (p := W) (q := W) hw
  obtain ⟨μ,x,hx,hμ⟩ := real_eigenvector f ho
  exact ⟨μ,x.val,fun hz => hx (Subtype.ext hz),congrArg Subtype.val hμ⟩

end TensorFrontiers.TR19.Small.Skew

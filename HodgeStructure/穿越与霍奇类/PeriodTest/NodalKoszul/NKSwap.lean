import Mathlib.Algebra.Algebra.Operations

/-! Two exchanges with an intermediate slot. The ambient commutative algebra
can be the rational function field after meromorphic trivialisation. -/
namespace NodalKoszul

variable {K R V : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]
  [AddCommMonoid V] [Module K V]
variable {E U B Z L : Submodule K R}

def row (e : E) (u : U) : ↥(E * U) :=
  ⟨(e : R) * (u : R), Submodule.mul_mem_mul e.2 u.2⟩

def Symmetric (E Z : Submodule K R) (f : E →ₗ[K] R →ₗ[K] V) : Prop :=
  ∀ x y : E, ∀ z ∈ Z, f x ((y : R) * z) = f y ((x : R) * z)

def Descends (E B Z : Submodule K R) (V : Type*) [AddCommMonoid V] [Module K V] : Prop :=
  ∀ f : E →ₗ[K] R →ₗ[K] V, Symmetric E Z f →
    ∃ g : R →ₗ[K] V, ∀ x : E, ∀ b ∈ B, g ((x : R) * b) = f x b

def block (f : ↥(E * U) →ₗ[K] R →ₗ[K] V) :
    U →ₗ[K] R →ₗ[K] E →ₗ[K] V :=
  { toFun := fun u ↦
      { toFun := fun b ↦
          { toFun := fun e ↦ f (row e u) b
            map_add' := by
              intro e e'
              rw [show row (e+e') u = row e u + row e' u from
                Subtype.ext (add_mul _ _ _), map_add]
              rfl
            map_smul' := by
              intro c e
              rw [show row (c • e) u = c • row e u from
                Subtype.ext (smul_mul_assoc _ _ _), map_smul]
              rfl }
        map_add' := by
          intro x y
          apply LinearMap.ext
          intro e
          exact map_add (f (row e u)) x y
        map_smul' := by
          intro c x
          apply LinearMap.ext
          intro e
          exact map_smul (f (row e u)) c x }
    map_add' := by
      intro u u'
      apply LinearMap.ext
      intro b
      apply LinearMap.ext
      intro e
      change f (row e (u+u')) b = f (row e u) b + f (row e u') b
      rw [show row e (u+u') = row e u + row e u' from
        Subtype.ext (mul_add _ _ _), map_add]
      rfl
    map_smul' := by
      intro c u
      apply LinearMap.ext
      intro b
      apply LinearMap.ext
      intro e
      change f (row e (c • u)) b = c • f (row e u) b
      rw [show row e (c • u) = c • row e u from
        Subtype.ext (mul_smul_comm _ _ _), map_smul]
      rfl }

theorem double_swap (incl : U * L ≤ Z)
    {f : ↥(E * U) →ₗ[K] R →ₗ[K] V} (h : Symmetric (E*U) Z f)
    (e e' : E) (u u' u'' : U) {z : R} (hz : z ∈ L) :
    f (row e u) ((u' : R) * ((e' : R) * ((u'' : R) * z))) =
      f (row e u') ((u : R) * ((e' : R) * ((u'' : R) * z))) := by
  have ha := h (row e u) (row e' u'') ((u' : R) * z)
    (incl (Submodule.mul_mem_mul u'.2 hz))
  have hb := h (row e u') (row e' u'') ((u : R) * z)
    (incl (Submodule.mul_mem_mul u.2 hz))
  change f (row e u) ((e' * (u'' : R)) * (u' * z)) =
    f (row e' u'') ((e * (u : R)) * (u' * z)) at ha
  change f (row e u') ((e' * (u'' : R)) * (u * z)) =
    f (row e' u'') ((e * (u' : R)) * (u * z)) at hb
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ha.trans
    ((congrArg (f (row e' u'')) (show (e * (u : R)) * (u' * z) =
      (e * (u' : R)) * (u * z) by ac_rfl)).trans hb.symm)

end NodalKoszul
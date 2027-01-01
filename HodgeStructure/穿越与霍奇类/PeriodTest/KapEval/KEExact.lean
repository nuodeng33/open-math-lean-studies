import Mathlib.Algebra.Module.LinearMap.Prod

namespace KapEval

variable {R M U : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]

def d (i : U →ₗ[R] M) (q : M →ₗ[R] U) : M →ₗ[R] M := i.comp q

def respects {L : Type} [AddCommGroup L] [Module R L]
    (f : M →ₗ[R] M) (g : L →ₗ[R] L) (a : M →ₗ[R] L) : Prop :=
  ∀ x, a (f x) = g (a x)

theorem square (i : U →ₗ[R] M) (q : M →ₗ[R] U)
    (zi : ∀ z, q (i z) = 0) (x : M) : d i q (d i q x) = 0 := by
  change i (q (i (q x))) = 0
  rw [zi, map_zero]

theorem descends (i : U →ₗ[R] M) (q : M →ₗ[R] U)
    (iq : Function.Surjective q) (exact0 : ∀ x, q x = 0 → ∃ z, i z = x)
    (F : M →ₗ[R] M) (f : respects (d i q) (d i q) F)
    (z : ∀ x, q (F x) = 0) {x y : M} (h : q x = q y) : F x = F y := by
  obtain ⟨w, hw⟩ := exact0 (x-y) (by rw [map_sub, h, sub_self])
  obtain ⟨u, hu⟩ := iq w
  rw [← sub_eq_zero, ← map_sub, ← hw, ← hu]
  change F (d i q u) = 0
  rw [f]
  change i (q (F u)) = 0
  rw [z, map_zero]

theorem through (i : U →ₗ[R] M) (q : M →ₗ[R] U) (ii : Function.Injective i)
    (iq : Function.Surjective q) (exact0 : ∀ x, q x = 0 → ∃ z, i z = x)
    (F : M →ₗ[R] M) (f : respects (d i q) (d i q) F)
    (z : ∀ x, q (F x) = 0) :
    ∃! A : U →ₗ[R] U, ∀ x, F x = i (A (q x)) := by
  have ex : ∀ v : U, ∃ w : U, ∀ x : M, q x = v → F x = i w := by
    intro v
    obtain ⟨y, hy⟩ := iq v
    obtain ⟨w, hw⟩ := exact0 (F y) (z y)
    refine ⟨w, ?_⟩
    intro x hx
    rw [hw]
    exact descends i q iq exact0 F f z (hx.trans hy.symm)
  let a : U → U := fun v => Classical.choose (ex v)
  have ha (x : M) : F x = i (a (q x)) := Classical.choose_spec (ex (q x)) x rfl
  have add (v w : U) : a (v+w) = a v + a w := by
    obtain ⟨x, rfl⟩ := iq v
    obtain ⟨y, rfl⟩ := iq w
    apply ii
    rw [← map_add, ← ha, map_add, map_add i, ← ha, ← ha]
  have scale (c : R) (v : U) : a (c • v) = c • a v := by
    obtain ⟨x, rfl⟩ := iq v
    apply ii
    rw [← map_smul, ← ha, map_smul, map_smul, ← ha]
  let A : U →ₗ[R] U := { toFun := a, map_add' := add, map_smul' := scale }
  refine ⟨A, ha, ?_⟩
  intro B hB
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := iq v
  exact ii ((hB x).symm.trans (ha x))

end KapEval

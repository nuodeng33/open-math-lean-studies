import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Basic

namespace KSRootGate

variable {R U V M : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup M]
  [Module R U] [Module R V] [Module R M]

def same (i : U × V →ₗ[R] M) (x y : M) : Prop :=
  ∃ v, x = y + i (0,v)

def act (i : U × V →ₗ[R] M) (p : M →ₗ[R] U) (x : M) : M :=
  i (p x,0)

theorem subzero (i : U × V →ₗ[R] M) (p : M →ₗ[R] U)
    (ex : ∀ x, p x = 0 ↔ ∃ w, x = i w) (w : U × V) : p (i w) = 0 :=
  (ex _).mpr ⟨w,rfl⟩

theorem same_top (i : U × V →ₗ[R] M) (p : M →ₗ[R] U)
    (ex : ∀ x, p x = 0 ↔ ∃ w, x = i w)
    (onto : Function.Surjective p) (x y : M) :
    p x = p y ↔ ∃ z, same i x (y + act i p z) := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,e⟩ := (ex (x-y)).mp (by rw [map_sub,h,sub_self])
    obtain ⟨z,rfl⟩ := onto u
    refine ⟨z,v,?_⟩
    rw [add_assoc, act, ← map_add]
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using (sub_eq_iff_eq_add'.mp e)
  · rintro ⟨z,v,rfl⟩
    simp only [act,map_add,subzero i p ex,add_zero]

/-- In the presentation modulo the second summand, the kernel and image of
    the folded parameter coincide. Its top is the first summand. -/
theorem folded (i : U × V →ₗ[R] M) (p : M →ₗ[R] U)
    (inj : Function.Injective i) (onto : Function.Surjective p)
    (ex : ∀ x, p x = 0 ↔ ∃ w, x = i w) :
    (∀ x y, p x = p y ↔ ∃ z, same i x (y + act i p z)) ∧
    (∀ x, act i p (act i p x) = 0) ∧
    (∀ x, same i (act i p x) 0 ↔ ∃ z, same i x (act i p z)) := by
  refine ⟨same_top i p ex onto,fun x => ?_,fun x => ?_⟩
  · rw [act,act,subzero i p ex]
    exact map_zero i
  · have ht := same_top i p ex onto x 0
    simp only [map_zero,zero_add] at ht
    rw [← ht]
    constructor
    · rintro ⟨v,h⟩
      rw [zero_add,act] at h
      exact congrArg Prod.fst (inj h)
    · intro h
      exact ⟨0,by rw [zero_add,act,h]⟩

end KSRootGate
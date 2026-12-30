import KSFullPatchComplete
import KSFullVeilAssignments
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace KSLive
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open Module

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]

def many (U : Type*) (a : M → N) (x : U → M) := fun i => a (x i)

theorem replicate (d : M → M) (e : N → N) (a : M → N) (p : ¬nullOne R d e a)
    (U : Type*) [Nonempty U] :
    ¬nullOne R (many U d) (many U e) (many U a) := by
  rintro ⟨H,c⟩
  obtain ⟨i⟩ := ‹Nonempty U›
  let k : M →ₗ[R] U → M := LinearMap.pi fun _ => LinearMap.id
  let h : (U → N) →ₗ[R] N := LinearMap.proj i
  exact p ⟨h.comp (H.comp k),fun x => congrFun (c (k x)) i⟩

variable [Module.IsReflexive R N]

def reverse (H : Module.Dual R N →ₗ[R] Module.Dual R M) :=
  -((Module.evalEquiv R N).symm.toLinearMap.comp (H.dualMap.comp (Module.Dual.eval R M)))

theorem turned (H : Module.Dual R N →ₗ[R] Module.Dual R M) (x : M)
    (φ : Module.Dual R N) : φ (reverse H x) = -(H φ x) := by
  simp [reverse]

theorem dualTest (d : Module.End R M) (e : Module.End R N) (a : M →ₗ[R] N)
    (p : ¬nullOne R d e a) :
    ¬nullOne R e.dualMap d.dualMap a.dualMap := by
  rintro ⟨H,h⟩
  refine p ⟨reverse H,fun x => ?_⟩
  apply (Module.evalEquiv R N).injective
  apply LinearMap.ext
  intro φ
  have z := DFunLike.congr_fun (h φ) x
  change φ (a x) = φ (e (reverse H x) - reverse H (d x))
  rw [map_sub,turned]
  change φ (a x) = e.dualMap φ (reverse H x) - _
  rw [turned]
  change φ (a x) = H φ (d x) - H (e.dualMap φ) x at z
  rw [z]
  abel

omit [Module.IsReflexive R N] in
theorem dualClosed (d : Module.End R M) (e : Module.End R N) (a : M →ₗ[R] N)
    (h : ∀ x, e (a x) + a (d x) = 0) :
    ∀ φ, d.dualMap (a.dualMap φ) + a.dualMap (e.dualMap φ) = 0 := by
  intro φ
  apply LinearMap.ext
  intro x
  change φ (a (d x))+φ (e (a x)) = 0
  rw [←map_add,add_comm,h,map_zero]

def visible (b : Bool) (d : Module.End R M) (e : Module.End R N) (a : M →ₗ[R] N) :=
  if b then
    (∀ φ, d.dualMap (a.dualMap φ) + a.dualMap (e.dualMap φ) = 0) ∧
      ∀ n : ℕ, ¬nullOne R (many (Fin (n+1)) e.dualMap) (many (Fin (n+1)) d.dualMap)
        (many (Fin (n+1)) a.dualMap)
  else
    (∀ x, e (a x) + a (d x) = 0) ∧
      ∀ n : ℕ, ¬nullOne R (many (Fin (n+1)) d) (many (Fin (n+1)) e) (many (Fin (n+1)) a)

theorem reflects (b : Bool) (d : Module.End R M) (e : Module.End R N) (a : M →ₗ[R] N)
    (h : ∀ x, e (a x) + a (d x) = 0) (k : ¬nullOne R d e a) :
    visible b d e a := by
  cases b
  · exact ⟨h,fun _ => replicate _ _ _ k _⟩
  exact ⟨dualClosed _ _ _ h,fun _ => replicate _ _ _ (dualTest _ _ _ k) _⟩

end
end KSLive
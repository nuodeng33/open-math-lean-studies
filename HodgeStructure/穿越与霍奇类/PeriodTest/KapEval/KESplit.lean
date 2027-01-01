import KEExact
import Mathlib.LinearAlgebra.Prod

namespace KapEval

variable {R M U : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]

def standard : (M × M) →ₗ[R] (M × M) :=
  (0 : (M × M) →ₗ[R] M).prod (LinearMap.fst R M M)

def enter (f : M →ₗ[R] M) : M →ₗ[R] (M × M) := f.prod LinearMap.id

def leave (f h : M →ₗ[R] M) : (M × M) →ₗ[R] M :=
  (h.comp (LinearMap.fst R M M)) + ((f.comp h).comp (LinearMap.snd R M M))

def lift (f h : M →ₗ[R] M) : (M × M) →ₗ[R] (M × M) :=
  ((f.comp h).comp (LinearMap.fst R M M)).prod (leave f h)

def endTerm (i : U →ₗ[R] M) (q : M →ₗ[R] U) (A : U →ₗ[R] U) :
    M →ₗ[R] M := i.comp (A.comp q)

theorem into (f : M →ₗ[R] M) (hs : ∀ x, f (f x) = 0) :
    respects f standard (enter f) := by
  intro x
  change (f (f x), f x) = ((0 : M), f x)
  rw [hs]

theorem out (f h : M →ₗ[R] M) (hs : ∀ x, f (f x) = 0) :
    respects standard f (leave f h) := by
  intro x
  change h 0 + f (h x.1) = f (h x.1 + f (h x.2))
  rw [map_zero, zero_add, map_add, hs, add_zero]

theorem flip (f h : M →ₗ[R] M) (hs : ∀ x, f (f x) = 0) :
    (enter f).comp (leave f h) = lift f h := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change f (h x.1 + f (h x.2)) = f (h x.1)
    rw [map_add, hs, add_zero]
  · rfl

theorem product (f h : M →ₗ[R] M) (hs : ∀ x, f (f x) = 0) :
    respects f f ((leave f h).comp (enter f)) := by
  intro x
  change leave f h (enter f (f x)) = f (leave f h (enter f x))
  rw [into f hs x, out f h hs]

theorem remnant (i : U →ₗ[R] M) (q : M →ₗ[R] U)
    (zi : ∀ z, q (i z) = 0) (N h : M →ₗ[R] M)
    (eq : ∀ x, q (N x) = q (h (i (q x)))) (x : M) :
    q ((N - (leave (d i q) h).comp (enter (d i q))) x) = 0 := by
  change q (N x - (h (i (q x)) + i (q (h x)))) = 0
  rw [map_sub, map_add, zi, add_zero, eq, sub_self]

theorem commuting_sub (f u v : M →ₗ[R] M) (hu : respects f f u)
    (hv : respects f f v) : respects f f (u-v) := by
  intro x
  change u (f x) - v (f x) = f (u x - v x)
  rw [hu, hv, map_sub]

end KapEval

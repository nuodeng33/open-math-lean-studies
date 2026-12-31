import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace KSShared
open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {f g : V →ₗ[K] V}

structure Isotropic (f g : V →ₗ[K] V) : Prop where
  zero : ∀ x, f (f x) = 0
  dual : ∀ x, f (g x) + g (f x) = x

namespace Isotropic

theorem range_eq (h : Isotropic f g) : LinearMap.range f = LinearMap.ker f := by
  apply le_antisymm
  · rintro a ⟨b,rfl⟩
    exact h.zero b
  · intro a ha
    change f a = 0 at ha
    exact ⟨g a, by simpa only [ha,map_zero,add_zero] using h.dual a⟩

theorem half [FiniteDimensional K V] (h : Isotropic f g) :
    2 * finrank K (LinearMap.ker f) = finrank K V := by
  have hh := f.finrank_range_add_finrank_ker
  rw [h.range_eq] at hh
  omega

end Isotropic

structure OrthogonalPair (f g u w : V →ₗ[K] V) : Prop where
  first : Isotropic f g
  second : Isotropic u w
  anti : ∀ x, f (u x) + u (f x) = 0
  antiDual : ∀ x, f (w x) + w (f x) = 0

namespace OrthogonalPair

variable {u w : V →ₗ[K] V}

def inside (f u : V →ₗ[K] V) (hu : ∀ x, f (u x) + u (f x) = 0) :
    LinearMap.ker f →ₗ[K] LinearMap.ker f :=
  u.restrict (p:=LinearMap.ker f) (q:=LinearMap.ker f) fun x hx => by
    change f x = 0 at hx
    change f (u x) = 0
    simpa only [hx,map_zero,add_zero] using hu x

theorem restrictIso (h : OrthogonalPair f g u w) :
    Isotropic (inside f u h.anti) (inside f w h.antiDual) := by
  constructor
  · intro x
    apply Subtype.ext
    exact h.second.zero x
  · intro x
    apply Subtype.ext
    exact h.second.dual x

theorem quarter [FiniteDimensional K V] (h : OrthogonalPair f g u w) :
    4 * finrank K (LinearMap.ker (inside f u h.anti)) = finrank K V := by
  have h₁ := h.first.half
  have h₂ := h.restrictIso.half
  omega

end OrthogonalPair

theorem transverse (f u : V →ₗ[K] V) (h : ∀ x, f (u x) + u (f x) = x)
    (x : V) (hf : f x = 0) (hu : u x = 0) : x = 0 := by
  simpa only [hf,hu,map_zero,add_zero] using (h x).symm

theorem count [FiniteDimensional K V] {u w : V →ₗ[K] V}
    (h : OrthogonalPair f g u w) (hd : finrank K V = 512) :
    finrank K (LinearMap.ker f) = 256 ∧
    finrank K (LinearMap.ker (OrthogonalPair.inside f u h.anti)) = 128 := by
  have h₁ := h.first.half
  have h₂ := h.quarter
  omega

end KSShared

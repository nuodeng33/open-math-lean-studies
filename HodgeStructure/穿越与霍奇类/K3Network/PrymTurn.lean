import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Module

namespace KSPrym

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- At a collision the two monodromies are scalar and unipotent. -/
def moved (θ : R) (N : V →ₗ[R] V) (x y : V) : V × V :=
  (θ • (x + N x) + (1-θ) • (x + θ • y),
   θ • (y + N y) - N (x + θ • y))

def jump (θ : R) (N : V →ₗ[R] V) (x y : V) : V :=
  (θ-1) • y - N x

theorem conjugacy (θ : R) (N : V →ₗ[R] V) (x y : V) :
    moved θ N x y = (x - θ • jump θ N x y, y + jump θ N x y) := by
  unfold moved jump
  rw [map_add, map_smul]
  congr 1 <;> module

theorem preserved (θ : R) (N : V →ₗ[R] V) (x y : V) :
    (moved θ N x y).1 + θ • (moved θ N x y).2 = x + θ • y := by
  rw [conjugacy]
  simp only
  module

theorem jump_image (θ : R) (N : V →ₗ[R] V) (x y : V) :
    jump θ N x (N y) = N ((θ-1) • y - x) := by
  rw [map_sub, map_smul]
  rfl

end KSPrym
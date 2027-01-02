import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Operators (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V

variable {L : Submodule K (Operators K V)} {e : V} {p : V →ₗ[K] K}

def ray (p : V →ₗ[K] K) (e : V) (a : K) : Operators K V :=
  1 + (a - 1) • p.smulRight e

def normalized (a : K) (p : V →ₗ[K] K) (e : V)
    (L : Submodule K (Operators K V)) : Prop :=
  ∀ f ∈ L,
    ray p e a * f * ray p e a⁻¹ ∈ L ∧ ray p e a⁻¹ * f * ray p e a ∈ L

def brackets (L : Submodule K (Operators K V)) : Prop :=
  ∀ f ∈ L, ∀ g ∈ L, f * g - g * f ∈ L

def acts (L : Submodule K (Operators K V)) : Prop :=
  ∀ P : Submodule K V, (∀ x ∈ P, ∀ f ∈ L, f x ∈ P) → P = ⊥ ∨ P = ⊤

variable {a : K}

theorem raydiff (f : Operators K V) :
    ray p e a * f * ray p e a⁻¹ - ray p e a⁻¹ * f * ray p e a =
    (a - a⁻¹) • (p.smulRight e * f - f * p.smulRight e) := by
  simp only [ray, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module

theorem comm (neq : a ≠ a⁻¹) (norm : normalized a p e L) {f : Operators K V}
    (hf : f ∈ L) : p.smulRight e * f - f * p.smulRight e ∈ L := by
  obtain ⟨h,g⟩ := norm f hf
  have hs := L.sub_mem h g
  rw [raydiff] at hs
  have hm := L.smul_mem (a-a⁻¹)⁻¹ hs
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr neq)] at hm

def lower (p : V →ₗ[K] K) (e x : V) : Operators K V :=
  p.smulRight (x - p x • e)

def upper (p : V →ₗ[K] K) (e : V) (q : V →ₗ[K] K) : Operators K V :=
  (q - q e • p).smulRight e

theorem block (hp : p e = 1) (neq : a ≠ a⁻¹) (norm : normalized a p e L)
    [CharZero K] (f : Operators K V) (hf : f ∈ L) :
    lower p e (f e) ∈ L ∧ upper p e (p.comp f) ∈ L := by
  have h := comm neq norm hf
  have h' := comm neq norm h
  have h₁ := L.sub_mem h' h
  have h₂ := L.add_mem h' h
  have d : (2:K) ≠ 0 := two_ne_zero
  constructor
  · have he : (2:K) • lower p e (f e) = p.smulRight e *
        (p.smulRight e * f - f * p.smulRight e) -
        (p.smulRight e * f - f * p.smulRight e) * p.smulRight e -
        (p.smulRight e * f - f * p.smulRight e) := by
      ext x
      simp [lower, smul_sub, hp]
      module
    rw [← he] at h₁
    have v := L.smul_mem (2:K)⁻¹ h₁
    rwa [inv_smul_smul₀ d] at v
  · have he : (2:K) • upper p e (p.comp f) = p.smulRight e *
        (p.smulRight e * f - f * p.smulRight e) -
        (p.smulRight e * f - f * p.smulRight e) * p.smulRight e +
        (p.smulRight e * f - f * p.smulRight e) := by
      ext x
      simp [upper, smul_sub, hp]
      module
    rw [← he] at h₂
    have v := L.smul_mem (2:K)⁻¹ h₂
    rwa [inv_smul_smul₀ d] at v

end OrbitCo
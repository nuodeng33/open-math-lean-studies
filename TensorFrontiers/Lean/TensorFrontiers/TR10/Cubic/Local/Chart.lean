module

public import TensorFrontiers.TR10.Cubic.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Local finite hypotheses on rows and their restricted products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

open scoped Matrix

/-- Finite data for an ordinary or a distinguished vertex. For an
ordinary vertex take A=0. The set B need not be ordered. -/
structure Chart (p : κ → ι → ℂ) (c : κ → ℂ) (i : ι) (A : κ → ℂ) where
  S : Finset κ
  B : Finset ι
  support : ∀ t, t ∈ S ↔ p t i ≠ 0
  maximal : ∀ y : κ → ℂ, (∀ j ∈ B, (∑ t ∈ S, c t * p t i * p t j * y t) = 0) →
    ∃ a : ι → ℂ, ∀ t ∈ S, y t = ∑ j ∈ B, a j * p t j
  kernel : ∀ y : κ → ℂ, (∀ x z : ι → ℂ,
      (∀ t ∈ S, p t ⬝ᵥ x = 0) → (∀ t ∈ S, p t ⬝ᵥ z = 0) →
      (∑ t ∈ Sᶜ, c t * y t * (p t ⬝ᵥ x) * (p t ⬝ᵥ z)) = 0) →
    ∃ (b : ℂ) (v : ι → ℂ), ∀ t ∉ S, y t = b * A t + p t ⬝ᵥ v

end TensorFrontiers.TR10.Cubic.Local

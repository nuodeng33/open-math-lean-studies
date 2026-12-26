module

public import TensorFrontiers.TR10.Basic

/-! Finite coordinates for cubic degenerations, with unrestricted convergence rates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Cubic

variable {ι κ : Type} [Fintype κ]


abbrev Cube (ι : Type) := ι → ι → ι → ℂ

def tri (c : κ → ℂ) (A B C : κ → ι → ℂ) : Cube ι :=
  fun i j k => ∑ t, c t * A t i * B t j * C t k

def cubes (c : κ → ℂ) (A : κ → ι → ℂ) : Cube ι := tri c A A A

def encode {n : ℕ} (e : Fin n ≃ ι) (T : Cube ι) : Tensor 3 n :=
  fun a => T (e (a 0)) (e (a 1)) (e (a 2))

structure Escape (T : Cube ι) (p : κ → ι → ℂ) (c : κ → ℂ) where
  q : ℕ → κ → ι → ℂ
  w : ℕ → κ → ℂ
  ε : ℕ → ℂ
  qlim : Tendsto q atTop (𝓝 p)
  wlim : Tendsto w atTop (𝓝 c)
  small : Tendsto ε atTop (𝓝 0)
  nz : ∀ n, ε n ≠ 0
  limit : Tendsto (fun n => (ε n)⁻¹ • cubes (w n) (q n)) atTop (𝓝 T)

end TensorFrontiers.TR10.Cubic

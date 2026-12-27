module

public import PolygonXC.Basic

/-! Numerical conditions used to compare an ascending step with the steps returning across it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC

variable {I : Type} [LinearOrder I]

def Price (C : I → I → ℝ) : Prop :=
  ∃ W : I → ℝ, (∀ i, 0 < W i) ∧
    (∀ i t j, i ≤ t → t < j → W t ≤ C i j * W i) ∧
    (∀ l t k, l ≤ t → t < k → W t ≤ C k l * W k) ∧
    (∀ i j l, i < j → l < j → W (max i l) ≤ C i j * C j l * W i)

def reverseCost (C : I → I → ℝ) (H : I → ℝ) (i j : Iᵒᵈ) : ℝ :=
  C j i * H j / H i

end PolygonXC

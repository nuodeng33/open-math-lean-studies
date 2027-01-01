import PrymSkew
import Mathlib.Tactic.Module

namespace KSPrym

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
variable {U W : Submodule k V} {α : V →ₗ[k] k}

theorem enters (u : V) (hu : u ∈ U) (ne : α u ≠ 0)
    (slide : ∀ x ∈ U, ∀ y ∈ U, α x • y - α y • x ∈ W)
    (v : V) (hv : v ∈ U) :
    v - (α u)⁻¹ • α v • u ∈ W := by
  have h := W.smul_mem (α u)⁻¹ (slide u hu v hv)
  rw [smul_sub, inv_smul_smul₀ ne] at h
  exact h

theorem extends_one (u : V) (hu : u ∈ U) (ne : α u ≠ 0)
    (slide : ∀ x ∈ U, ∀ y ∈ U, α x • y - α y • x ∈ W)
    (both : ∀ z, ∃ x ∈ U, ∃ y ∈ W, x + y = z) :
    ∀ z, ∃ w ∈ W, ∃ a : k, w + a • u = z := by
  intro z
  obtain ⟨x,hx,y,hy,rfl⟩ := both z
  have h := enters u hu ne slide x hx
  refine ⟨_, W.add_mem h hy, (α u)⁻¹ * α x, ?_⟩
  module

end KSPrym
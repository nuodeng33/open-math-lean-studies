import FibreSlopeWhole

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem one_linear [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hr : Function.Injective r) (hd : Function.Injective d)
    {x : V} (h : ∀ i, Solves Q r (d i) x)
    (large : Module.finrank ℚ A < Fintype.card ι) : x ∈ A :=
  return_of_many hr hd h ((lift_dim hr).trans_lt large)

theorem one_orthogonal {x : V} {t : ℚ} {B : V → V → ℚ}
    (hb : ∀ z : W, z ≠ 0 → 0 < B (tilt Q r t z) (r z))
    (hx : ∀ y ∈ A, B x y = 0) (ht : Solves Q r t x) : x = 0 := by
  obtain ⟨u, rfl⟩ := ht
  by_cases hu : u = 0
  · rw [hu, map_zero]
  · exact (ne_of_gt (hb u hu) (hx _ (r u).property)).elim

end FibreSlope

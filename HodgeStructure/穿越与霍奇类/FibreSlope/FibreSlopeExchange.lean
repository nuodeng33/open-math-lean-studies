import FibreSlopeBase

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}

theorem exchange {x : V} {s t : ℚ} (h : Solves Q r s x) :
    ∃ y : A, Solves Q r t (x + (t - s) • (y : V)) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨r z, z, shift Q r t s z⟩

theorem disjoint_lifts (h : Disjoint S A) {s t : ℚ} (hne : s ≠ t)
    (hr : Function.Injective r) {z : W}
    (u : tilt Q r s z ∈ S) (v : tilt Q r t z ∈ S) : z = 0 := by
  have hi := S.sub_mem u v
  rw [shift Q r s t, add_sub_cancel_left] at hi
  have he := (Submodule.disjoint_def.mp h) _ hi (A.smul_mem (s-t) (r z).property)
  have hy : (r z : V) = 0 := (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  apply hr
  rw [map_zero]
  exact Subtype.ext hy

end FibreSlope

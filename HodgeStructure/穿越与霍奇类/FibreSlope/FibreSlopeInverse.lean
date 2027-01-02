import FibreSlopeShifts

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}
variable {P : Type*} [AddCommGroup P] [Module ℚ P]
variable {E : V →ₗ[ℚ] P} {L H : W →ₗ[ℚ] P}

theorem inverse_eq (hE : Function.Injective E)
    (hL : ∀ z, L z = E (Q z)) (hH : ∀ z, H z = E (r z : V))
    (t : ℚ) (z : W) (x : V) :
    L z + t • H z = E x ↔ tilt Q r t z = x := by
  rw [hL, hH, tilt_eval, ← map_smul, ← map_add, hE.eq_iff]

theorem lift_iff (hE : Function.Injective E)
    (hL : ∀ z, L z = E (Q z)) (hH : ∀ z, H z = E (r z : V))
    (t : ℚ) (x : V) :
    (∃ z, L z + t • H z = E x) ↔ Solves Q r t x := by
  simp only [Solves, LinearMap.mem_range, inverse_eq hE hL hH]

end FibreSlope

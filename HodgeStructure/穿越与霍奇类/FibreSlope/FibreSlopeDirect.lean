import FibreSlopeInverse

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}
variable {P : Type*} [AddCommGroup P] [Module ℚ P]
variable {E : V →ₗ[ℚ] P} {L H : W →ₗ[ℚ] P}

theorem inj_of_positive {B : V → V → ℚ} (bz : ∀ x, B x 0 = 0)
    (hp : ∀ z : W, z ≠ 0 → 0 < B (Q z) (r z)) : Function.Injective r := by
  intro x y h
  by_contra he
  have hk := hp (x-y) (sub_ne_zero.mpr he)
  rw [map_sub r, h, sub_self, Submodule.coe_zero, bz] at hk
  exact (lt_irrefl (0 : ℚ)) hk

theorem many_polarizations [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hE : Function.Injective E)
    (hL : ∀ z, L z = E (Q z)) (hH : ∀ z, H z = E (r z : V))
    {B : V → V → ℚ} (bz : ∀ x, B x 0 = 0)
    (hp : ∀ z : W, z ≠ 0 → 0 < B (Q z) (r z))
    (hd : Function.Injective d) {x : V}
    (solutions : ∀ i, ∃ z, L z + d i • H z = E x)
    (large : Module.finrank ℚ A < Fintype.card ι) : x ∈ A := by
  exact one_linear (inj_of_positive bz hp) hd
    (fun i => (lift_iff hE hL hH (d i) x).mp (solutions i)) large

end FibreSlope

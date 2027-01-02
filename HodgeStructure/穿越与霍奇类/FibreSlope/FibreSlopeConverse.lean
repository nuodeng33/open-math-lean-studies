import FibreSlopeDirect

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}
variable {P : Type*} [AddCommGroup P] [Module ℚ P]
variable {E : V →ₗ[ℚ] P} {L H : W →ₗ[ℚ] P}

theorem just_one [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hE : Function.Injective E)
    (hL : ∀ z, L z = E (Q z)) (hH : ∀ z, H z = E (r z : V))
    {B : V → V → ℚ} (bz : ∀ x, B x 0 = 0)
    (hp : ∀ z : W, z ≠ 0 → 0 < B (Q z) (r z))
    {t : ℚ} (hA : A ≤ S) (solutions : ∀ x ∈ S, ∃ z, L z + t • H z = E x) :
    A = S :=
  whole (inj_of_positive bz hp) hA (fun x hx => (lift_iff hE hL hH t x).mp (solutions x hx))

theorem fibre_division {x : V} {Y : Type*} (R : Y → V) (F : Y → P)
    (hE : Function.Injective E) (hF : ∀ z, F z = E (R z))
    (hA : ∀ v, v ∈ A ↔ ∃ z, R z = v) :
    (∃ z, F z = E x) ↔ x ∈ A := by
  simp only [hA, hF, hE.eq_iff]

end FibreSlope

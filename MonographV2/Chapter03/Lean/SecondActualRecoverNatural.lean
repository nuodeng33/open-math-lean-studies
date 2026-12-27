import SixthOriginalSourceNatural
import BRowNaturalFull

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R S : Type} [CommRing R] [Nontrivial R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable (φ : R →+* S)
set_option maxHeartbeats 620000

theorem second_secS_map {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    (secS Y w).map φ=secS (Y.map φ) (mapRowInput φ w) := by
  let g : R →ₐ[ℚ] S := {φ with commutes' := map_algebra_rat φ}
  exact secS_map g hy w

theorem second_recover_map {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    φ ∘ recover Y w = recover (Y.map φ) (mapRowInput φ w) := by
  let g : R →ₐ[ℚ] S := {φ with commutes' := map_algebra_rat φ}
  exact recover_map g hy w

#print axioms second_secS_map
#print axioms second_recover_map
end
end MultiplicationBudget.BRowBridge

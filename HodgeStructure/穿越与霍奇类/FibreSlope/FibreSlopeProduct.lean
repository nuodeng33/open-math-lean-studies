import FibreSlopeStability

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem product_relation (hr : Function.Injective r) (hs : Disjoint S A)
    (hz : ∀ i, tilt Q r (d i) (z i) ∈ S) (h : ∑ i, z i = 0)
    (s : Finset ι) :
    ∑ i, (∏ j ∈ s, (d i - d j)) • z i = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert a s ha ih =>
    simp only [prod_insert ha, mul_smul]
    exact stable_relation hr hs
      (stable_targets hz (fun i => ∏ j ∈ s, (d i - d j))) ih (d a)

end FibreSlope

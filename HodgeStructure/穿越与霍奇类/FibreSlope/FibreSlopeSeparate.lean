import FibreSlopeProduct

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem separate (hr : Function.Injective r) (hs : Disjoint S A)
    (hd : Function.Injective d) (hz : ∀ i, tilt Q r (d i) (z i) ∈ S)
    (h : ∑ i, z i = 0) (k : ι) : z k = 0 := by
  let s := univ.erase k
  have e := product_relation hr hs hz h s
  have ho : ∀ i ∈ univ, i ≠ k → (∏ j ∈ s, (d i - d j)) • z i = 0 := by
    intro i _ hi
    have him : i ∈ s := mem_erase.mpr ⟨hi,mem_univ _⟩
    rw [prod_eq_zero him (sub_self _), zero_smul]
  rw [sum_eq_single k ho (by simp)] at e
  have hne : (∏ j ∈ s, (d k - d j)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (fun he => (mem_erase.mp hi).1 (hd he.symm))
  exact (smul_eq_zero.mp e).resolve_left hne

end FibreSlope

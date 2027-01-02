import FibreSlopeDimension

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem bound [FiniteDimensional ℚ W] (hr : Function.Injective r)
    (hd : Function.Injective d) {x : V} (hx : x ∉ A)
    (h : ∀ i, Solves Q r (d i) x) :
    Fintype.card ι ≤ Module.finrank ℚ W := by
  have hm : ∀ i, ∃ v, tilt Q r (d i) v = x := h
  choose v hv using hm
  have hs : Disjoint (Submodule.span ℚ {x}) A :=
    (Submodule.disjoint_span_singleton.mpr (fun h => (hx h).elim)).symm
  refine dimension (Q := Q) (z := v) hr hs hd (fun i => ?_) ?_
  · rw [hv i]
    exact Submodule.subset_span (by simp)
  · intro i hi
    apply hx
    rw [← hv i, hi, map_zero]
    exact A.zero_mem

theorem return_of_many [FiniteDimensional ℚ W] (hr : Function.Injective r)
    (hd : Function.Injective d) {x : V} (h : ∀ i, Solves Q r (d i) x)
    (large : Module.finrank ℚ W < Fintype.card ι) : x ∈ A := by
  by_contra hx
  exact (not_lt_of_ge (bound hr hd hx h)) large

end FibreSlope

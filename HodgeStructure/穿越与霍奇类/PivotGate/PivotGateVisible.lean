import PivotGateMain

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}

structure Missing (P : Module.End K V) (A : Submodule K V) (z : V) : Prop extends Mark P A where
  fixed : P z = z
  not_mem : z ∉ A
  line : ∀ v, ∃ c : K, P v = c • z

variable {z : V}

theorem coefficient_zero (h : Missing P A z) {c : K} (hc : c • z ∈ A) : c = 0 := by
  by_contra hn
  apply h.not_mem
  have hm := A.smul_mem c⁻¹ hc
  rwa [inv_smul_smul₀ hn] at hm

theorem coefficient_eq (h : Missing P A z) {a b : K} (hc : a • z - b • z ∈ A) : a = b := by
  rw [← sub_smul] at hc
  exact sub_eq_zero.mp (coefficient_zero h hc)

end PivotGate

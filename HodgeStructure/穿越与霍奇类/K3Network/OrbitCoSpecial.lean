import OrbitCoDual
import Mathlib.LinearAlgebra.Trace

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {L : Submodule K (Operators K V)} {e : V} {p : V →ₗ[K] K}

variable {a : K} [CharZero K] [FiniteDimensional K V]

theorem special (hp : p e = 1) (neq : a ≠ a⁻¹) (norm : normalized a p e L)
    (br : brackets L) (irr : acts L) :
    LinearMap.ker (LinearMap.trace K V) ≤ L := by
  intro f hf
  let b := Module.Free.chooseBasis K V
  have sum : (∑ i, ((b.coord i).comp f).smulRight (b i)) = f := by
    ext x
    simp [Module.Basis.coord_apply]
  have ht : (∑ i, ((b.coord i).comp f) (b i)) = 0 := by
    have h := congrArg (LinearMap.trace K V) sum
    rw [map_sum] at h
    simp only [LinearMap.trace_smulRight] at h
    exact h.trans hf
  have hm : (∑ i, (((b.coord i).comp f).smulRight (b i) -
      ((b.coord i).comp f) (b i) • p.smulRight e)) ∈ L :=
    Submodule.sum_mem L fun i _ => matrixUnit hp neq norm br irr _ _
  rwa [Finset.sum_sub_distrib, sum, ← Finset.sum_smul, ht, zero_smul, sub_zero] at hm

end OrbitCo
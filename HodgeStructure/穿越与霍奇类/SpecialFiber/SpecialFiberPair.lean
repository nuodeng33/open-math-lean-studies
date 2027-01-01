import SpecialFiberBlock

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}

variable {ω : V →ₗ[K] K}

def Detected (A : Submodule K V) (ω : V →ₗ[K] K) : Prop :=
  ∃ z ∈ A, ω z ≠ 0

theorem inactive (h : ¬Detected A ω) : A ≤ ker ω := by
  intro z hz
  exact mem_ker.mpr (by_contra fun hn => h ⟨z,hz,hn⟩)

theorem blind {t u : Module.End K V} (h : ¬Detected A ω)
    (hf : Small A (t-u)) (z : V) : ω (t z) = ω (u z) := by
  have hs := mem_ker.mp (inactive h (hf z))
  rwa [LinearMap.sub_apply,map_sub,sub_eq_zero] at hs

theorem test_one {t u : Module.End K V} (hf : Small A (t-u))
    {z : V} (hne : ω (t z) ≠ ω (u z)) : Detected A ω := by
  refine ⟨(t-u) z,hf z,?_⟩
  rwa [LinearMap.sub_apply,map_sub,sub_ne_zero]

end SpecialFiber

import SpecialFiberFixed

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}

variable {ω : V →ₗ[K] K}

theorem across {W U : Type*} [AddCommGroup W] [AddCommGroup U]
    [Module K W] [Module K U] (g : W →ₗ[K] V) (i : W →ₗ[K] U) (p : U →ₗ[K] W)
    (hp : ∀ w, p (i w) = w) (hx : ∀ y, ω (g (p y)) = 0) (w : W) :
    ω (g w) = 0 := by
  simpa only [hp] using hx (i w)

theorem remain {ι : Type*} (s : Finset ι) (t : Module.End K V) (f : ι → Module.End K V)
    (ht : ∀ z, ω (t z) = ω z) (hf : ∀ i ∈ s, ∀ z, ω (f i z) = 0) (z : V) :
    ω ((t+∑ i ∈ s, f i) z) = ω z := by
  rw [LinearMap.add_apply,LinearMap.sum_apply,map_add,map_sum,ht,
      Finset.sum_eq_zero (fun i hi => hf i hi z),add_zero]

end SpecialFiber

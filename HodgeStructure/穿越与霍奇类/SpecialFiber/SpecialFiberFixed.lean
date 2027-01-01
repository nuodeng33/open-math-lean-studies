import SpecialFiberPair

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {R : Type*} [Ring R]
variable (c : Extension R A)
variable {ω : V →ₗ[K] K}

theorem fixed (e : R) (t : Module.End K V) (he : Small A (c.rep e - t))
    (hf : ∀ z, ω (t z) = ω z) (h : ¬Detected A ω) (z : V) :
    ω (c.rep e z) = ω z :=
  (blind h he z).trans (hf z)

theorem detected_of_zero (e : R) (t : Module.End K V) (he : Small A (c.rep e - t))
    (hf : ∀ z, ω (t z) = ω z) {z : V} (hz : ω z ≠ 0)
    (hr : reduction c e = 0) : Detected A ω :=
  ⟨t z,recover_source c e t he hr z,by rw [hf z]; exact hz⟩

theorem active (e : R) (t : Module.End K V) (he : Small A (c.rep e - t))
    (hf : ∀ z, ω (t z) = ω z) {z : V} (hz : ω z ≠ 0) (h : ¬Detected A ω) :
    reduction c e ≠ 0 :=
  fun hr => h (detected_of_zero c e t he hf hz hr)

end SpecialFiber

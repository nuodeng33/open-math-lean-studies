import SpecialFiberSingle

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {R : Type*} [Ring R]
variable (c : Extension R A)
variable {ω : V →ₗ[K] K}

variable {ι : Type*} [Fintype ι]

theorem marked_sum (t : Module.End K V) (f : ι → Module.End K V)
    (ht : ∀ z, ω (t z) = ω z) (hf : ∀ i, Returning ω (f i)) (z : V) :
    ω ((t+∑ i, f i) z) = ω z :=
  remain _ t f ht (fun i _ => loses (hf i)) z

theorem read_sum (e : R) (t : Module.End K V) (f : ι → Module.End K V)
    (ht : ∀ z, ω (t z) = ω z) (hf : ∀ i, Returning ω (f i))
    (he : Small A (c.rep e - (t+∑ i, f i))) (h : ¬Detected A ω) (z : V) :
    ω (c.rep e z) = ω z :=
  fixed c e _ he (marked_sum t f ht hf) h z

theorem recover_sum (e : R) (t : Module.End K V) (f : ι → Module.End K V)
    (ht : ∀ z, ω (t z) = ω z) (hf : ∀ i, Returning ω (f i))
    (he : Small A (c.rep e - (t+∑ i, f i))) {z : V} (hz : ω z ≠ 0)
    (hu : Small A (c.rep e)) : Detected A ω :=
  detected_of_zero c e _ he (marked_sum t f ht hf) hz (on_small c e hu)

end SpecialFiber

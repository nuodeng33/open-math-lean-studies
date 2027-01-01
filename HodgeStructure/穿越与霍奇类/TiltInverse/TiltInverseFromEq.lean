import TiltInverseProve

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}
variable {ι : Type*} [Fintype ι]
variable {W D : ι → ℕ} {u : ι → ℕ → V} {r : ℕ}


theorem single_class (he : E ∈ A) (hc : C ∈ A) (hd : Divides E C (-3))
    (hu : ∀ j i, E (u j i) = u j (i+1))
    (ht : ∀ j, u j (W j + 1) = 0)
    (hs : ∀ j, Initial E C (W j) (u j))
    (h : ∀ j, D j + r < W j + 1) : HasInverse A E r (Inputs u D) :=
  obtain_inverse he hc (fun j => third_lowers hd (hu j) (ht j) (hs j)) h

end TiltInverse

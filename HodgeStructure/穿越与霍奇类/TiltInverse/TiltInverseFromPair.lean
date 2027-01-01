import TiltInverseFromEq

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}
variable {ι : Type*} [Fintype ι]
variable {W D : ι → ℕ} {u : ι → ℕ → V} {r : ℕ}


theorem two_classes {z : ℚ} (hz : Safe z) (he : E ∈ A) (hc : C ∈ A) (hg : G ∈ A)
    (hd : Divides E C z) (hd' : Divides E ((-z) • G) z⁻¹)
    (hu : ∀ j i, E (u j i) = u j (i+1)) (ht : ∀ j, u j (W j + 1) = 0)
    (hs : ∀ j, Initial E C (W j) (u j)) (hs' : ∀ j, Initial E ((-z) • G) (W j) (u j))
    (h : ∀ j, D j + r < W j + 1) : HasInverse A E r (Inputs u D) :=
  obtain_inverse he (with_adj A he hc hg)
    (fun j => combined hz hd hd' (hu j) (ht j) (hs j) (hs' j)) h

end TiltInverse

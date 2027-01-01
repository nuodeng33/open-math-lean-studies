import TiltInverseDirect

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}
variable {ι : Type*} [Fintype ι]
variable {W D : ι → ℕ} {u : ι → ℕ → V} {r : ℕ}

theorem inverse_tilt {q : ℚ} (hq : 0 < q) (ho : q ≠ 1)
    (he : E ∈ A) (hc : C ∈ A) (hg : G ∈ A)
    (hu : ∀ j i, i+1 < W j → E (u j i) = u j (i+1))
    (hd : ∀ j i, i+1 < W j → C (u j (i+1)) = coeff (-q) (W j) (i+1) • u j i)
    (ht : ∀ j i, i+1 < W j → G (u j (i+1)) = coeff (-q) (W j) (W j - (i+1)) • u j i)
    (h : ∀ j, D j + r < W j) : HasInverse A E r (Inputs u D) :=
  obtain_inverse he (with_adj A he hc hg) (fun j =>
    all_chains (good_tilt hq ho) (hu j) (hd j) (ht j)) h

end TiltInverse

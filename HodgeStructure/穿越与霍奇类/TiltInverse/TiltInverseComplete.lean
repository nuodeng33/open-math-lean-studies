import TiltInverseFinal

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}
variable {ι : Type*} [Fintype ι]
variable {W D : ι → ℕ} {u : ι → ℕ → V} {r : ℕ}


theorem every_tilt {q : ℚ} (hp : 0 < q) (ho : q ≠ 1) (he : E ∈ A)
    (hc : C ∈ A) (hg : G ∈ A) (hd : Divides E C (-q)) (ht' : Transposed E G (-q))
    (hu : ∀ j i, E (u j i) = u j (i+1)) (ht : ∀ j, u j (W j + 1) = 0)
    (hs : ∀ j, Initial E C (W j) (u j)) (hs' : ∀ j, Initial E (q • G) (W j) (u j))
    (h : ∀ j, D j + r < W j + 1) : HasInverse A E r (Inputs u D) := by
  have hz := good_tilt hp ho
  apply two_classes hz he hc hg hd (reverse_relation hz.1 ht') hu ht hs _ h
  simpa only [neg_neg] using hs'

end TiltInverse

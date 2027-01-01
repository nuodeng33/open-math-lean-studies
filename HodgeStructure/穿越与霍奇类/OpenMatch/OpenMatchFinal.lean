import OpenMatchImage

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {I J : Type*} [Finite I]

theorem finite_compression (D : System ι M) (k : ℕ) (hs : s.card = 2*k+2)
    (r : I → ι → ι) (t : J → ι → ι)
    (hr : ∀ i, Pairs s (r i)) (ht : ∀ j, Pairs s (t j))
    {U : Submodule ℚ M} [Module.Finite ℚ U] (hU : ∀ i, D.value s (r i) ∈ U)
    (hsmall : Module.finrank ℚ U < (mat s r t).rank) : D.pair = 0 := by
  apply too_small D k hs r t hr ht
  refine lt_of_le_of_lt (Submodule.finrank_mono ?_) hsmall
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact hU i

end OpenMatch

import OpenMatchFactor

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {z : ι} {U : Submodule ℚ M}

variable {I J : Type*} [Finite I]

theorem anchored_rank (D : System ι M) (hd : Keeps D z U) (h : D.pair ∉ U)
    (hz : z ∈ s) (k : ℕ) (hs : s.card = 2*k+2)
    (r : I → ι → ι) (t : J → ι → ι)
    (hr : ∀ i, Pairs s (r i)) (ht : ∀ j, Pairs s (t j)) :
    (mat s r t).rank ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range (U.mkQ ∘ D.value s ∘ r))) := by
  obtain ⟨f,hf⟩ := anchored_map D hd h hz k hs r t hr ht
  exact factor_bound _ _ f hf

end OpenMatch

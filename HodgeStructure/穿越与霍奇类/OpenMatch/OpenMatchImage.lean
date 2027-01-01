import OpenMatchRank

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {I J : Type*} [Finite I]

theorem required (D : System ι M) (h : D.pair ≠ 0) (k : ℕ) (hs : s.card = 2*k+2)
    (r : I → ι → ι) (t : J → ι → ι)
    (hr : ∀ i, Pairs s (r i)) (ht : ∀ j, Pairs s (t j)) :
    (mat s r t).rank ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (D.value s ∘ r))) := by
  obtain ⟨f,hf⟩ := coordinates D h k hs r t hr ht
  exact factor_bound _ _ f hf

theorem too_small (D : System ι M) (k : ℕ) (hs : s.card = 2*k+2)
    (r : I → ι → ι) (t : J → ι → ι)
    (hr : ∀ i, Pairs s (r i)) (ht : ∀ j, Pairs s (t j))
    (hb : Module.finrank ℚ (Submodule.span ℚ (Set.range (D.value s ∘ r))) <
      (mat s r t).rank) : D.pair = 0 := by
  by_contra h
  exact (not_lt_of_ge (required D h k hs r t hr ht)) hb

end OpenMatch

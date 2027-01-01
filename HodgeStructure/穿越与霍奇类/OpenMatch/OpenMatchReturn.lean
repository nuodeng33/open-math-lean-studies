import OpenMatchRootRank

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {z : ι} {U : Submodule ℚ M}

variable {I J : Type*} [Finite I]

theorem compression (D : System ι M) (hd : Keeps D z U)
    (hz : z ∈ s) (k : ℕ) (hs : s.card = 2*k+2)
    (r : I → ι → ι) (t : J → ι → ι)
    (hr : ∀ i, Pairs s (r i)) (ht : ∀ j, Pairs s (t j))
    {V : Submodule ℚ (M ⧸ U)} [Module.Finite ℚ V]
    (hv : ∀ i, U.mkQ (D.value s (r i)) ∈ V)
    (hc : Module.finrank ℚ V < (mat s r t).rank) :
    D.pair ∈ U := by
  by_contra h
  refine (not_lt_of_ge (anchored_rank D hd h hz k hs r t hr ht)) ?_
  refine lt_of_le_of_lt (Submodule.finrank_mono ?_) hc
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact hv i

end OpenMatch

import OpenMatchRootTest

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {z : ι} {U : Submodule ℚ M}

variable {I J : Type*}

theorem anchored_map (D : System ι M) (hd : Keeps D z U) (h : D.pair ∉ U)
    (hz : z ∈ s) (k : ℕ) (hs : s.card = 2*k+2)
    (r : I → ι → ι) (t : J → ι → ι)
    (hr : ∀ i, Pairs s (r i)) (ht : ∀ j, Pairs s (t j)) :
    ∃ f : (M ⧸ U) →ₗ[ℚ] (J → ℚ), (mat s r t).col = f ∘ (U.mkQ ∘ D.value s ∘ r) := by
  choose b hb using (fun j => anchored_test D hd h (ht j) hz k hs)
  refine ⟨LinearMap.pi b, ?_⟩
  funext i j
  exact (hb j _ (hr i)).symm

end OpenMatch

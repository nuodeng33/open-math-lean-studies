import OpenMatchProbe

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {I J : Type*}

noncomputable def mat (s : Finset ι) (p : I → ι → ι) (q : J → ι → ι) : Matrix J I ℚ :=
  Matrix.of (fun j i => bit s (p i) (q j))

theorem coordinates (D : System ι M) (h : D.pair ≠ 0) (k : ℕ) (hs : s.card = 2*k+2)
    (r : I → ι → ι) (t : J → ι → ι)
    (hr : ∀ i, Pairs s (r i)) (ht : ∀ j, Pairs s (t j)) :
    ∃ f : M →ₗ[ℚ] (J → ℚ), (mat s r t).col = f ∘ (D.value s ∘ r) := by
  choose b hb using (fun j => scalar_test D h (ht j) k hs)
  refine ⟨LinearMap.pi b, ?_⟩
  funext i j
  exact (hb j _ (hr i)).symm

end OpenMatch

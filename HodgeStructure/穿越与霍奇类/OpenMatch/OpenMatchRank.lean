import OpenMatchDual

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {I J : Type*} [Finite I]

theorem factor_bound (v : I → M) (A : Matrix J I ℚ) (f : M →ₗ[ℚ] (J → ℚ))
    (h : A.col = f ∘ v) :
    A.rank ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range v)) := by
  rw [← Matrix.finrank_span_range_col,h,Set.range_comp,← Submodule.map_span]
  let _ := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  exact Submodule.finrank_map_le _ _

end OpenMatch

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Prod

namespace KSPrym

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
variable {W : Submodule k V}

def extendOne (W : Submodule k V) (u : V) : (W × k) →ₗ[k] V where
  toFun x := x.1.val + x.2 • u
  map_add' x y := by
    change (x.1.val + y.1.val) + (x.2+y.2) • u = _ + _
    rw [add_smul, add_add_add_comm]
  map_smul' c x := by
    change c • x.1.val + (c*x.2) • u = c • (x.1.val + x.2 • u)
    rw [smul_add, mul_smul]

theorem extend_bound [FiniteDimensional k V] (u : V)
    (full : ∀ z, ∃ w ∈ W, ∃ a : k, w + a • u = z) :
    Module.finrank k V ≤ Module.finrank k W + 1 := by
  have sur : Function.Surjective (extendOne W u) := by
    intro z
    obtain ⟨w, hw, a, h⟩ := full z
    exact ⟨(⟨w,hw⟩,a), h⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective sur

end KSPrym
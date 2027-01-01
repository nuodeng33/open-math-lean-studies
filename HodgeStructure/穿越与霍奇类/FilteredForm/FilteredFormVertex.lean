import FilteredFormVanishing
import Mathlib.LinearAlgebra.Matrix.Rank

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)
variable {J : Type*}

structure Adapted (b : Module.Basis J 𝕜 T) (w : J → ℤ) : Prop where
  enters : ∀ j, b j ∈ graded D (w j)
  drops : ∀ j, ∀ t ∈ graded D (w j+1), b.coord j t = 0

theorem dual_level {b : Module.Basis J 𝕜 T} {w : J → ℤ} (hb : Adapted D b w)
    (ho : Opposite D) {v : T} {j : J} (hv : D.form v = b.coord j) :
    v ∈ graded D (-(w j)) := by
  rw [show -w j = -(w j+1)+1 by omega,exact_test D ho]
  rw [neg_neg]
  intro t ht
  rw [hv]
  exact hb.drops j t ht

end FilteredForm

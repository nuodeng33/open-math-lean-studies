import ReuseRead
import Mathlib.LinearAlgebra.Dual.Lemmas

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]


theorem separate {x : J → V} {mark : Dual K V} (hm : ∀ i, mark (x i) = 1)
    (inj : Function.Injective x) (i j : J) (ne : i ≠ j) :
    ∃ f : Dual K V, f (x i) = 1 ∧ f (x j) = 0 := by
  obtain ⟨f,h⟩ := Module.Projective.exists_dual_eq_one K
    (sub_ne_zero.mpr (inj.ne ne) : x i - x j ≠ 0)
  refine ⟨f - f (x j) • mark,?_,?_⟩
  · rw [map_sub] at h
    simpa [hm] using h
  · simp [hm]

end Reuse
end

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]


def formula (f : T →ₗ[K] V) (y : V) (d : ℕ) (z : Dual K V → Fin d → T) : Prop :=
  ∀ w : Dual K V, (w y)^d + ∑ i : Fin d, w (f (z w i)) * (w y)^(d-1-i.val) = 0

theorem detect {f : T →ₗ[K] V} {y : V} {d : ℕ} {z : Dual K V → Fin d → T}
    (h : formula f y d z) {w : Dual K V} (hw : w y ≠ 0) :
    ∃ i, w (f (z w i)) ≠ 0 := by
  by_contra! hs
  have a := h w
  simp [hs] at a
  exact hw a.1

theorem separator {y : V} {U : Submodule K V} (hy : y ∉ U) :
    ∃ w : Dual K V, w y ≠ 0 ∧ ∀ v ∈ U, w v = 0 := by
  obtain ⟨w,hw,e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  refine ⟨w,hw,fun v hv => ?_⟩
  have hz : w v ∈ U.map w := ⟨v,hv,rfl⟩
  rwa [e,Submodule.mem_bot] at hz

end Extract
end

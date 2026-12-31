import TorelliScalar
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace Torelli
open Module LinearMap

variable {H ι : Type*} [AddCommGroup H] [Module ℚ H]

theorem separate {U : Submodule ℚ H} {a : H} (ha : a ∉ U) :
    ∃ f : H →ₗ[ℚ] ℚ, U ≤ LinearMap.ker f ∧ f a ≠ 0 := by
  have hx : U.mkQ a ≠ 0 := by simpa using ha
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hx
  refine ⟨f.comp U.mkQ,fun x hx => LinearMap.mem_ker.mpr ?_,hf⟩
  have hzero : U.mkQ x = 0 := by simpa using hx
  rw [LinearMap.comp_apply,hzero,map_zero]

theorem span_by_tests (A : Submodule ℚ H) (blocks : ι → Submodule ℚ H) :
    A ≤ ⨆ i, blocks i ↔
      ∀ f : H →ₗ[ℚ] ℚ, (∃ a ∈ A, f a ≠ 0) → ∃ i, ¬ blocks i ≤ LinearMap.ker f := by
  constructor
  · rintro h f ⟨a,ha,hf⟩
    by_contra! h0
    exact hf ((iSup_le h0) (h ha))
  · intro h a ha
    by_contra hx
    obtain ⟨f,hf,hx⟩ := separate hx
    obtain ⟨i,hi⟩ := h f ⟨a,ha,hx⟩
    exact hi ((le_iSup blocks i).trans hf)

theorem gap_test (A : Submodule ℚ H) (blocks : ι → Submodule ℚ H)
    (sub : ∀ i, blocks i ≤ A) :
    (⨆ i, blocks i) ≠ A ↔
    ∃ f : H →ₗ[ℚ] ℚ, (∃ a ∈ A, f a ≠ 0) ∧ ∀ i, blocks i ≤ LinearMap.ker f := by
  have eqv : (⨆ i, blocks i) = A ↔ A ≤ ⨆ i, blocks i :=
    ⟨fun e => e.ge, fun h => le_antisymm (iSup_le sub) h⟩
  rw [ne_eq,eqv,span_by_tests]
  push Not
  rfl

end Torelli

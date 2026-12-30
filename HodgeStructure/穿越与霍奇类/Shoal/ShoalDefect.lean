import ShoalTrace
import Mathlib.LinearAlgebra.Isomorphisms

namespace LocalArity
noncomputable section
variable {R : Type*} [CommRing R] {ι : Type}

def star (K : Submodule R (ι → R)) : shifted K →ₗ[R] R where
  toFun v := v.val none
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def digit (K : Submodule R (ι → R)) := (coefficients K).mkQ.comp (star K)

theorem digit_onto (K : Submodule R (ι → R)) : Function.Surjective (digit K) := by
  intro x
  obtain ⟨b,rfl⟩ := (coefficients K).mkQ_surjective x
  obtain ⟨v,hv,he⟩ := all_values K b
  exact ⟨⟨v,hv⟩,congrArg (coefficients K).mkQ he⟩

variable [Fintype ι]

def spent (K : Submodule R (ι → R)) := (proper K).comap (shifted K).subtype

theorem spent_ker (K : Submodule R (ι → R)) : spent K = LinearMap.ker (digit K) := by
  rw [digit,LinearMap.ker_comp,Submodule.ker_mkQ]
  ext v
  exact exact_test v.property

theorem defect (K : Submodule R (ι → R)) :
    ∃ e : (shifted K ⧸ spent K) ≃ₗ[R] (R ⧸ coefficients K),
      ∀ v : shifted K, e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (v.val none) := by
  let u := Submodule.quotEquivOfEq _ _ (spent_ker K)
  let w := (digit K).quotKerEquivOfSurjective (digit_onto K)
  refine ⟨u.trans w,fun v => ?_⟩
  rw [LinearEquiv.trans_apply]
  dsimp only [u,w]
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end
end LocalArity

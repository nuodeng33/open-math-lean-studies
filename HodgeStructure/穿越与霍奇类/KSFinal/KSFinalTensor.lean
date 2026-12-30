import KSFinalRetraction
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

open scoped TensorProduct
open PiTensorProduct
open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


def onPower (f : M →ₗ[K] N) (j : ℕ) : TensorPower K j M →ₗ[K] TensorPower K j N :=
  PiTensorProduct.map fun _ => f

theorem onPower_tprod (f : M →ₗ[K] N) (j : ℕ) (v : Fin j → M) :
    onPower f j (tprod K v) = tprod K (f ∘ v) := PiTensorProduct.map_tprod _ _

def wedgeQuotient (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (j : ℕ) :
    TensorPower K j M →ₗ[K] ⋀[K]^j M :=
  PiTensorProduct.lift (exteriorPower.ιMulti K j).toMultilinearMap

theorem wedge_tprod (j : ℕ) (v : Fin j → M) :
    wedgeQuotient K M j (tprod K v) = exteriorPower.ιMulti K j v :=
  PiTensorProduct.lift.tprod (φ := (exteriorPower.ιMulti K j).toMultilinearMap) _

theorem wedge_natural (f : M →ₗ[K] N) (j : ℕ) :
    (wedgeQuotient K N j).comp (onPower f j) =
      (exteriorPower.map j f).comp (wedgeQuotient K M j) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,onPower_tprod,
    wedge_tprod,exteriorPower.map_apply_ιMulti]

theorem toTensor_natural (f : M →ₗ[K] N) (j : ℕ) :
    (exteriorPower.toTensorPower K N j).comp (exteriorPower.map j f) =
      (onPower f j).comp (exteriorPower.toTensorPower K M j) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti,exteriorPower.toTensorPower_apply_ιMulti,
    map_sum, Units.smul_def,map_zsmul,onPower_tprod]
  rfl

theorem wedge_factorial (j : ℕ) :
    (wedgeQuotient K M j).comp (exteriorPower.toTensorPower K M j) =
      j.factorial • LinearMap.id := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hs (σ : Equiv.Perm (Fin j)) : (σ.sign : ℤ) •
      exteriorPower.ιMulti K j (fun i => v (σ i)) = exteriorPower.ιMulti K j v :=
    ((exteriorPower.ιMulti K j).map_congr_perm v σ).symm
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, exteriorPower.toTensorPower_apply_ιMulti, map_sum, Units.smul_def,
    map_zsmul,wedge_tprod,hs,Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

def altSection (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (j : ℕ) :
    (⋀[K]^j M) →ₗ[K] TensorPower K j M :=
  (j.factorial : K)⁻¹ • exteriorPower.toTensorPower K M j

theorem wedge_altSection [CharZero K] (j : ℕ) (a : ⋀[K]^j M) :
    wedgeQuotient K M j (altSection K M j a) = a := by
  have h := DFunLike.congr_fun (wedge_factorial (K := K) (M := M) j) a
  rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply] at h
  rw [altSection, LinearMap.smul_apply, map_smul,h, ← Nat.cast_smul_eq_nsmul K,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

theorem altSection_natural (f : M →ₗ[K] N) (j : ℕ) (a : ⋀[K]^j M) :
    altSection K N j (exteriorPower.map j f a) = onPower f j (altSection K M j a) := by
  rw [altSection,altSection,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    ← LinearMap.comp_apply, toTensor_natural, LinearMap.comp_apply]

end
end KSFinal

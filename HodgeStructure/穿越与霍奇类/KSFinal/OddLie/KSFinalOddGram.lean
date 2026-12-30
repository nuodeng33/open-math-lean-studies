import KSFinalOddInternal
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace KSFinal
noncomputable section
namespace OddLie



variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℚ X] [Module ℚ Y]
    (B : Y →ₗ[ℚ] Module.Dual ℚ Y) (T : X →ₗ[ℚ] Y)

/-- Only the restriction of the ambient pairing to the actual image
    needs to be nonsingular. The full pairing may be indefinite. -/
def nondeg := ∀ x : X, (∀ z : X, B (T x) (T z)=0) → T x=0

def pairBack : Y →ₗ[ℚ] Module.Dual ℚ X := T.dualMap.comp B

theorem pairBack_val (y : Y) (x : X) : pairBack B T y x=B y (T x) := rfl

theorem gram_injective (hb : nondeg B T) (ht : Function.Injective T) :
    Function.Injective ((pairBack B T).comp T) := by
  intro x y he
  have hz : (pairBack B T).comp T (x-y)=0 := by rw [map_sub,he,sub_self]
  have h : T (x-y)=0 := hb _ (fun z => LinearMap.congr_fun hz z)
  apply ht
  exact sub_eq_zero.mp (by rwa [map_sub] at h)

variable [FiniteDimensional ℚ X]

def gramEquiv (hb : nondeg B T) (ht : Function.Injective T) : X ≃ₗ[ℚ] Module.Dual ℚ X :=
  ((pairBack B T).comp T).linearEquivOfInjective
    (gram_injective B T hb ht) Subspace.dual_finrank_eq.symm

def readBack (hb : nondeg B T) (ht : Function.Injective T) : Y →ₗ[ℚ] X :=
  (gramEquiv B T hb ht).symm.toLinearMap.comp (pairBack B T)

theorem readBack_eval (hb : nondeg B T) (ht : Function.Injective T) (x : X) :
    readBack B T hb ht (T x)=x :=
  (gramEquiv B T hb ht).symm_apply_apply x

theorem readBack_natural (hb : nondeg B T) (ht : Function.Injective T)
    (C : Y →ₗ[ℚ] Module.Dual ℚ Y) (hc : nondeg C T)
    (y : Y) (hy : y∈LinearMap.range T) :
    readBack B T hb ht y=readBack C T hc ht y := by
  obtain ⟨x,rfl⟩ := hy
  rw [readBack_eval,readBack_eval]

end OddLie
end
end KSFinal

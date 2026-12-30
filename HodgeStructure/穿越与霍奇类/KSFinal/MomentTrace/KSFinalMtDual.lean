import KSFinalMtMinor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace KSFinal
namespace MomentTrace



variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- The multiplicative pairing attached to a linear functional. -/
noncomputable def readDual (f : B →ₗ[K] K) : B →ₗ[K] Module.Dual K B where
  toFun y :=
    { toFun := fun x => f (x * y)
      map_add' := by intro x x'; simp [add_mul]
      map_smul' := by intro a x; simp }
  map_add' := by intro y y'; ext x; simp [mul_add]
  map_smul' := by intro a y; ext x; simp

theorem dual_onto [FiniteDimensional K B] (f : B →ₗ[K] K)
    (hf : ∀ y, (∀ x, f (x * y) = 0) → y = 0) :
    Function.Surjective (readDual f) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := readDual f)
    (Subspace.dual_finrank_eq (K := K) (V := B)).symm).mp ?_
  intro y z hy
  apply sub_eq_zero.mp
  apply hf
  intro x
  have hz : f (x * y) = f (x * z) := DFunLike.congr_fun hy x
  rw [mul_sub, map_sub, hz, sub_self]

variable {S : Type*} [CommRing S] [Algebra K S] [Algebra S B]

omit [Algebra K B] in
theorem composite_faithful (μ : S →ₗ[K] K) (ℓ : B →ₗ[S] S)
    (hμ : ∀ s, (∀ a, μ (a * s) = 0) → s = 0)
    (hℓ : ∀ y, (∀ x, ℓ (x * y) = 0) → y = 0)
    (y : B) (h : ∀ x, μ (ℓ (x * y)) = 0) : y = 0 := by
  apply hℓ
  intro x
  apply hμ
  intro a
  simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using h (a • x)

/-- Over a Frobenius base, every linear coordinate on the top of the
pairing algebra is picked out by multiplication into a socle line. -/
theorem lift_coordinate [FiniteDimensional K B] [IsScalarTower K S B]
    (μ : S →ₗ[K] K) (ℓ : B →ₗ[S] S)
    (hμ : ∀ s, (∀ a, μ (a * s) = 0) → s = 0)
    (hℓ : ∀ y, (∀ x, ℓ (x * y) = 0) → y = 0)
    (u : S) (φ : Module.Dual K B)
    (hφ : ∀ (a : S) (x : B), φ (a • x) = μ (a * u) * φ x) :
    ∃ y : B, ∀ x, ℓ (x * y) = φ x • u := by
  let f := μ.comp (ℓ.restrictScalars K)
  obtain ⟨y, hy⟩ := dual_onto f (composite_faithful μ ℓ hμ hℓ) φ
  have he (z : B) : μ (ℓ (z * y)) = φ z := DFunLike.congr_fun hy z
  refine ⟨y, fun x => sub_eq_zero.mp (hμ _ ?_)⟩
  intro a
  have h := he (a • x)
  rw [hφ, smul_mul_assoc, map_smul, smul_eq_mul] at h
  rw [mul_sub, map_sub, h, mul_smul_comm, map_smul, smul_eq_mul, mul_comm, sub_self]

end MomentTrace
end KSFinal

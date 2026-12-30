import KSFinalMtScalar

namespace KSFinal
namespace MomentTrace



variable {ι R B : Type*} [Fintype ι] [CommRing R]
variable [CommRing B] [Algebra R B]

/-- Pairing values against finitely many test monomials. -/
noncomputable def testMap (ℓ : B →ₗ[R] R) (b : ι → B) : B →ₗ[R] (ι → R) where
  toFun x i := ℓ (x * b i)
  map_add' x y := by ext i; simp [add_mul]
  map_smul' c x := by ext i; simp

theorem pairing_zero [IsDomain R] (ℓ : B →ₗ[R] R) (b : ι → B)
    (hs : ∀ y : B, ∃ d : R, d ≠ 0 ∧ ∃ c : ι → R, d • y = ∑ i, c i • b i)
    (x : B) (hx : testMap ℓ b x = 0) (y : B) : ℓ (x * y) = 0 := by
  have hz (i : ι) : ℓ (x * b i) = 0 := congrFun hx i
  obtain ⟨d, hd, c, hc⟩ := hs y
  apply (mul_eq_zero.mp (show d * ℓ (x * y) = 0 from ?_)).resolve_left hd
  rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, hc, Finset.mul_sum, map_sum]
  simp [hz]

theorem test_injective [IsDomain R] (ℓ : B →ₗ[R] R) (b : ι → B)
    (hs : ∀ y : B, ∃ d : R, d ≠ 0 ∧ ∃ c : ι → R, d • y = ∑ i, c i • b i)
    (hd : ∀ x : B, (∀ y, ℓ (x * y) = 0) → x = 0) :
    Function.Injective (testMap ℓ b) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hd
  apply pairing_zero ℓ b hs
  rw [map_sub, hxy, sub_self]

theorem finite_order [IsDomain R] [IsNoetherianRing R] (ℓ : B →ₗ[R] R) (b : ι → B)
    (hs : ∀ y : B, ∃ d : R, d ≠ 0 ∧ ∃ c : ι → R, d • y = ∑ i, c i • b i)
    (hd : ∀ x : B, (∀ y, ℓ (x * y) = 0) → x = 0) :
    Module.Finite R B := by
  have : IsNoetherian R B :=
    isNoetherian_of_injective (testMap ℓ b) (test_injective ℓ b hs hd)
  infer_instance

end MomentTrace
end KSFinal

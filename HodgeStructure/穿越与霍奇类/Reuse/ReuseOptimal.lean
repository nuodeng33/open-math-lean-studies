import ReuseSpectrum

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]

open scoped TensorProduct
variable [Fintype J]
variable {W : Type*} [AddCommGroup W] [Module K W]

open Polynomial

theorem optimal {x : J → V} {mark : Dual K V} (hm : ∀ i, mark (x i) = 1)
    (inj : Function.Injective x) (y : J → W) :
    ∃ T : Tape K V J →ₗ[K] Tape K V J ⊗[K] W,
      (∀ i, T (encode K x i) = encode K x i ⊗ₜ[K] y i) ∧
      (∀ (u : End K (Tape K V J)) (w : End K W) (a : J → J),
         (∀ i, u (encode K x i) = encode K x (a i)) →
         (∀ i, w (y i) = y (a i)) →
         ∀ z ∈ hull K (encode K x), T (u z) = TensorProduct.map u w (T z)) ∧
      finrank K (hull K (encode K x)) = Fintype.card J ∧
      (∀ {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
          (u : End K M) (f : J → End K M) (t : M) (_ : t ≠ 0)
          (b : J → K) (_ : Function.Injective b),
         (∀ i, f i t = b i • t) → (∀ i, (f i).charpoly = u.charpoly) →
         finrank K (hull K (encode K x)) ≤ finrank K M) := by
  obtain ⟨T,h,r,d,_⟩ := simultaneous hm inj y
  refine ⟨T,h,r,d,?_⟩
  intro M _ _ _ u f t ht b ib w e
  exact sharp hm inj u f ht ib w e

end Reuse
end

import ReuseEquivariant
import ReuseRadical

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]

open scoped TensorProduct
variable [Fintype J]
variable {W : Type*} [AddCommGroup W] [Module K W]

open Polynomial

theorem simultaneous {x : J → V} {mark : Dual K V} (hm : ∀ i, mark (x i) = 1)
    (inj : Function.Injective x) (y : J → W) :
    ∃ T : Tape K V J →ₗ[K] Tape K V J ⊗[K] W,
      (∀ i, T (encode K x i) = encode K x i ⊗ₜ[K] y i) ∧
      (∀ (u : End K (Tape K V J)) (w : End K W) (a : J → J),
         (∀ i, u (encode K x i) = encode K x (a i)) →
         (∀ i, w (y i) = y (a i)) →
         ∀ z ∈ hull K (encode K x), T (u z) = TensorProduct.map u w (T z)) ∧
      finrank K (hull K (encode K x)) = Fintype.card J ∧
      (∀ (p : K[X]) (b : J → K), Function.Injective b → p.Monic →
          (∀ i, p.eval (b i) = 0) →
          finrank K (hull K (encode K x)) ≤ p.natDegree) := by
  obtain ⟨T, e⟩ := return_tape hm inj y
  refine ⟨T,e,move e,width hm inj,?_⟩
  intro p b h hp hb
  exact (width hm inj).le.trans (count_roots h hp hb)

end Reuse
end

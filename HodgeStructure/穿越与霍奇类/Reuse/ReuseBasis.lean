import ReuseReaders
import Mathlib.LinearAlgebra.TensorProduct.Map

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]


open scoped TensorProduct
variable [Fintype J]
variable {W : Type*} [AddCommGroup W] [Module K W]

theorem digits {x : J → V} {mark : Dual K V} (hm : ∀ i, mark (x i) = 1)
    (inj : Function.Injective x) :
    ∃ f : J → Dual K (Tape K V J), (∀ i, f i (encode K x i) = 1) ∧
         ∀ i j, i ≠ j → f i (encode K x j) = 0 := by
  choose f hit miss using reader hm inj
  exact ⟨f,hit,miss⟩

theorem width {x : J → V} {mark : Dual K V} (hm : ∀ i, mark (x i) = 1)
    (inj : Function.Injective x) :
    finrank K (hull K (encode K x)) = Fintype.card J := by
  obtain ⟨f,hit,miss⟩ := digits hm inj
  exact exact_price hit miss

theorem return_tape {x : J → V} {mark : Dual K V} (hm : ∀ i, mark (x i) = 1)
    (inj : Function.Injective x) (y : J → W) :
    ∃ T : Tape K V J →ₗ[K] Tape K V J ⊗[K] W,
      ∀ i, T (encode K x i) = encode K x i ⊗ₜ[K] y i := by
  obtain ⟨f,hit,miss⟩ := digits hm inj
  exact ⟨_,output hit miss (fun i => encode K x i ⊗ₜ[K] y i)⟩

end Reuse
end

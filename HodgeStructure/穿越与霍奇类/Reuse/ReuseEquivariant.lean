import ReuseBasis

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]

open scoped TensorProduct
variable {W : Type*} [AddCommGroup W] [Module K W]


theorem move {x : J → V} {y : J → W} {T : V →ₗ[K] V ⊗[K] W}
    (use : ∀ i, T (x i) = x i ⊗ₜ[K] y i)
    (u : End K V) (w : End K W) (a : J → J)
    (hu : ∀ i, u (x i) = x (a i)) (hw : ∀ i, w (y i) = y (a i)) :
    ∀ z ∈ hull K x, T (u z) = TensorProduct.map u w (T z) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨i,rfl⟩ := h
    rw [hu,use,use,TensorProduct.map_tmul,hu,hw]
  | zero => simp
  | add _ _ _ _ l r => rw [map_add,map_add,map_add,map_add,l,r]
  | smul c _ _ ih => rw [map_smul,map_smul,map_smul,map_smul,ih]

end Reuse
end

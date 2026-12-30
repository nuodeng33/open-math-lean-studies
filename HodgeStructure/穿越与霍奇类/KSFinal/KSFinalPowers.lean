import KSFinalComponents

open scoped TensorProduct
open PiTensorProduct

namespace KSFinal
noncomputable section

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {I : Type*} [Fintype I] {Y : I → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

/-- A finite resolution of the identity can be used simultaneously in all tensor slots.
    No assumption that the input tensor is pure or a product of invariants. -/
theorem resolve_tensor (k : ℕ) (u : ∀ i, Y i →ₗ[K] X) (d : ∀ i, X →ₗ[K] Y i)
    (h : (∑ i, (u i).comp (d i)) = LinearMap.id) (x : TensorPower K k X) :
    (∑ p : Fin k → I, PiTensorProduct.map (fun j => u (p j))
      (PiTensorProduct.map (fun j => d (p j)) x)) = x := by
  let f : (Fin k → Module.End K X) →ₘₗ[K] Module.End K (TensorPower K k X) :=
    PiTensorProduct.mapMultilinear (σ₁₂ := RingHom.id K) K (fun _ => X) (fun _ => X)
  have hh := f.map_sum (fun (_ : Fin k) (i : I) => (u i).comp (d i))
  simp only [h] at hh
  have hv : f (fun _ => LinearMap.id) = LinearMap.id := PiTensorProduct.map_id
  rw [hv] at hh
  have ht := DFunLike.congr_fun hh.symm x
  simp only [LinearMap.sum_apply,LinearMap.id_apply] at ht
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro p _
  change _ = PiTensorProduct.map (fun j => (u (p j)).comp (d (p j))) x
  rw [PiTensorProduct.map_comp, LinearMap.comp_apply]

omit [Fintype I] in
theorem tensor_intertwine {k : ℕ} {p : Fin k → I} (d : ∀ i, X →ₗ[K] Y i)
    (α : Module.End K X) (β : ∀ i, Module.End K (Y i))
    (h : ∀ i, (d i).comp α = (β i).comp (d i))
    (x : TensorPower K k X) :
    PiTensorProduct.map (fun j => β (p j)) (PiTensorProduct.map (fun j => d (p j)) x) =
      PiTensorProduct.map (fun j => d (p j)) (onPower α k x) := by
  simp only [onPower,← LinearMap.comp_apply,← PiTensorProduct.map_comp,h]

omit [Fintype I] in
theorem tensor_intertwine_back {k : ℕ} {p : Fin k → I} (u : ∀ i, Y i →ₗ[K] X)
    (α : Module.End K X) (β : ∀ i, Module.End K (Y i))
    (h : ∀ i, (u i).comp (β i) = α.comp (u i))
    (x : ⨂[K] j, Y (p j)) :
    onPower α k (PiTensorProduct.map (fun j => u (p j)) x) =
      PiTensorProduct.map (fun j => u (p j)) (PiTensorProduct.map (fun j => β (p j)) x) := by
  simp only [onPower,← LinearMap.comp_apply,← PiTensorProduct.map_comp,h]

end
end KSFinal

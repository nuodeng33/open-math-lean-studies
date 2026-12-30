import KSFinalRegular

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}

namespace Frame
variable (B : Frame Q n)

variable [Invertible (2:K)]

def sharp (f : M →ₗ[K] K) : M := ∑ i, ((Q (B.b i))⁻¹ * f (B.b i)) • B.b i

theorem sharp_val (f : M →ₗ[K] K) : (QuadraticMap.associated Q) (B.sharp f) = f := by
  apply B.b.ext
  intro i
  rw [sharp,LinearMap.map_sum₂,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj
    rw [LinearMap.map_smul₂, QuadraticMap.associated_isOrtho.mpr (B.orth hj),smul_zero])]
  rw [LinearMap.map_smul₂,QuadraticMap.associated_eq_self_apply,
    smul_eq_mul,mul_comm, ← mul_assoc,mul_inv_cancel₀ (B.norm i),one_mul]

omit [Invertible (2:K)] in
theorem sharp_sym (f g : M →ₗ[K] K) : f (B.sharp g) = g (B.sharp f) := by
  simp only [sharp,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sharp_unique (f : M →ₗ[K] K) (x : M) (h : (QuadraticMap.associated Q) x = f) :
    x = B.sharp f := by
  let := Module.Finite.of_basis B.b
  have hd : Module.finrank K M = Module.finrank K (M →ₗ[K] K) := by
    rw [Module.finrank_linearMap K K,Module.finrank_self,mul_one]
  have hi : Function.Injective (QuadraticMap.associated Q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
      (fun g => ⟨B.sharp g,B.sharp_val g⟩)
  exact hi (h.trans (B.sharp_val f).symm)

theorem sharp_invariant (C : Frame Q n) (f : M →ₗ[K] K) : B.sharp f = C.sharp f :=
  C.sharp_unique f _ (B.sharp_val f)

theorem sharp_transport (L : Q →qᵢ Q) (hL : Function.Surjective L) (f : M →ₗ[K] K) :
    L (B.sharp (f.comp L.toLinearMap)) = B.sharp f := by
  apply B.sharp_unique
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hL y
  have hv (z : M) : (QuadraticMap.associated Q) (L z) (L x) =
      (QuadraticMap.associated Q) z x := by
    simp only [QuadraticMap.associated_apply, ← map_add,L.map_app]
  rw [hv,B.sharp_val]
  rfl

def inverse (c : K) (f g : M →ₗ[K] K) := c⁻¹ * g (B.sharp f)

omit [Invertible (2:K)] in
theorem inverse_sum (c : K) (f g : M →ₗ[K] K) :
    B.inverse c f g = ∑ i, (c*Q (B.b i))⁻¹ * (f (B.b i) * g (B.b i)) := by
  rw [inverse,sharp,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_inv_rev]
  ring

theorem inverse_natural (L : Q →qᵢ Q) (hL : Function.Surjective L) (c : K) (f g : M →ₗ[K] K) :
    B.inverse c (f.comp L.toLinearMap) (g.comp L.toLinearMap) = B.inverse c f g := by
  rw [inverse,inverse,LinearMap.comp_apply]
  exact congrArg (fun x => c⁻¹ * g x) (B.sharp_transport L hL f)

end Frame
end
end KSFinal

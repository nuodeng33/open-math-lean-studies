import KSFinalMask

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


/-- An adjoint operation with respect to an auxiliary pairing. -/
structure Adjoint (K A : Type*) [Field K] [Ring A] [Algebra K A] where
  ρ : Module.End K A
  involutive : ∀ x, ρ (ρ x) = x
  reverse : ∀ x y, ρ (x*y) = ρ y * ρ x

namespace Adjoint

variable [Invertible (2:K)] (J : Adjoint K A)

def mask : Module.End K A := ⅟(2:K) • (LinearMap.id + J.ρ)

theorem mask_val (x : A) : J.mask x = ⅟(2:K) • (x + J.ρ x) := rfl

theorem mask_fixed {x : A} (hx : J.ρ x = x) : J.mask x = x := by
  rw [mask_val,hx,← two_smul K,smul_smul,invOf_mul_self,one_smul]

theorem mask_image (x : A) : J.ρ (J.mask x) = J.mask x := by
  rw [mask_val,map_smul,map_add,J.involutive,add_comm]

theorem mask_idem : J.mask * J.mask = J.mask := by
  apply LinearMap.ext
  exact fun x => J.mask_fixed (J.mask_image x)

end Adjoint

namespace Family

variable (F : Family K I A) (J : Adjoint K A) (hf : ∀ i, J.ρ (F.E i) = F.E i)
include hf

theorem τ_adjoint (i : I) (x : A) : J.ρ (F.τ i x) = F.τ i (J.ρ x) := by
  change J.ρ (F.E i * (x * ((F.ν i)⁻¹ • F.E i))) =
    F.E i * (J.ρ x * ((F.ν i)⁻¹ • F.E i))
  rw [J.reverse,J.reverse,hf,map_smul,hf,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,mul_assoc]

variable [Fintype I] (L : A →ₗ[K] K)

theorem proj_adjoint (x : A) : J.ρ (F.proj L x) = F.proj L x := by
  rw [F.proj_val,map_sum]
  simp only [map_smul,hf]

variable [Invertible (2:K)] (hL : ∀ x y, L (x*y) = L (y*x)) (hJ : ∀ x, L (J.ρ x) = L x)
include hL hJ

theorem proj_mask : F.proj L * J.mask = F.proj L := by
  have hp (x : A) : F.proj L (J.ρ x) = F.proj L x := by
    rw [F.proj_val,F.proj_val]
    apply Finset.sum_congr rfl
    intro i _
    have h := hJ (x*F.E i)
    rw [J.reverse,hf,hL x] at h
    rw [h]
  apply LinearMap.ext
  intro x
  change F.proj L (J.mask x) = F.proj L x
  rw [J.mask_val,map_smul,map_add,hp,← two_smul K,smul_smul,invOf_mul_self,one_smul]

end Family
end
end KSFinal

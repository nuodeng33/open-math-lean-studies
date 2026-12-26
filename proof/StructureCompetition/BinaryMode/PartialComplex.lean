module

public import StructureCompetition.BinaryMode.HiddenLine

/-! A sharp square tensor has an orthogonal slice and a skew slice missing just one axis. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n : ℕ} {T : Tensor n n} {b : BinaryFrame} {v : Vec n}

def PartialComplex (J : Vec n →ₗ[ℝ] Vec n) (v : Vec n) : Prop :=
  (∀ y, ⟪J y,y⟫=0) ∧ J v=0 ∧ ∀ y, ‖J y‖^2=‖y‖^2-⟪v,y⟫^2

theorem partial_skew {J : Vec n →ₗ[ℝ] Vec n} (h : PartialComplex J v) (x y : Vec n) :
    ⟪J x,y⟫ = -⟪x,J y⟫ :=
  skew_of_alt (K := J.toContinuousLinearMap) h.1 x y

theorem exceptional_slices (hn : 0<n) (hs : spectral T=1) (he : energy T=2*(n:ℝ)-1)
    (hv : ‖v‖=1) (hz : T (b 0 ⊗ₜ[ℝ] v)=0) :
    ∃ (A : Vec n ≃ₗᵢ[ℝ] Vec n) (J : Vec n →ₗ[ℝ] Vec n), PartialComplex J v ∧
      ∀ x y, T (x ⊗ₜ[ℝ] y) = A (⟪b 1,x⟫ • y + ⟪b 0,x⟫ • J y) := by
  have loss : OneLoss T := by rw [OneLoss,hs,one_pow,mul_one]; exact he
  have formula (x y) : ‖T (x ⊗ₜ[ℝ] y)‖^2 =
      ‖x‖^2 * ‖y‖^2 - (⟪b 0,x⟫ * ⟪v,y⟫)^2 := by
    have h := defect_identity hn loss (b.orthonormal.1 0) hv hz x y
    rw [hs,one_pow,one_mul,one_mul] at h
    linarith only [h]
  have ho : ⟪b 0,b 1⟫=0 := b.orthonormal.2 (by decide)
  have e₁ (y) : ‖pencil T (b 1) y‖=‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pencil_apply,formula,b.orthonormal.1,ho]
    ring
  let F : Vec n →ₗᵢ[ℝ] Vec n := ⟨(pencil T (b 1)).toLinearMap,e₁⟩
  let A := F.toLinearIsometryEquiv (by rfl)
  let J := A.symm.toLinearEquiv.toLinearMap.comp (pencil T (b 0)).toLinearMap
  have hJ (y) : A (J y) = T (b 0 ⊗ₜ[ℝ] y) :=
    A.apply_symm_apply (T (b 0 ⊗ₜ[ℝ] y))
  have hA (y) : A y=T (b 1 ⊗ₜ[ℝ] y) := rfl
  have e₀ (y) : ‖T (b 0 ⊗ₜ[ℝ] y)‖^2=‖y‖^2-⟪v,y⟫^2 := by
    rw [formula,b.orthonormal.1,real_inner_self_eq_norm_sq,b.orthonormal.1]
    ring
  refine ⟨A,J,⟨?_,?_,?_⟩,?_⟩
  · intro y
    have hp := formula (b 0+b 1) y
    rw [add_tmul,map_add,norm_add_sq_real,norm_add_sq_real,inner_add_right,
      real_inner_self_eq_norm_sq,b.orthonormal.1,b.orthonormal.1,ho,e₀,←hA,
      LinearIsometryEquiv.norm_map] at hp
    rw [←A.inner_map_map,hJ]
    linarith only [hp]
  · apply A.injective
    rw [hJ,hz,map_zero]
  · intro y
    rw [←A.norm_map (J y),hJ,e₀]
  · intro x y
    conv_lhs => rw [binary_frame b x,add_tmul,←smul_tmul',←smul_tmul',map_add,map_smul,map_smul]
    rw [map_add,map_smul,map_smul,hJ,hA,add_comm]

end
end StructureCompetition.BinaryMode

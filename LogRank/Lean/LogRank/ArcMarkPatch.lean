module

public import LogRank.ArcBase
public import LogRank.ArcMarkJoint

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ} {a b u : ℝ} {G J : Op Z d}

theorem nested_rev (hG : Gᵀ = G) (hJ : Jᵀ = J) (hg : G*J = G) :
    J*G = G := by
  simpa only [transpose_mul,hG,hJ] using congrArg Matrix.transpose hg

theorem nested_diff (gG : G*G = G) (gJ : J*J = J) (hg : G*J = G) (hj : J*G = G) :
    (J-G)*(J-G) = J-G := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,gJ,hj,hg,gG,sub_self,sub_zero]

theorem nested_patch (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (u : ℝ) :
    patch G J u * (patch G J u)ᵀ = G + u^2 • (J-G) := by
  have hj := nested_rev hG hJ hg
  have h₁ : (J-G)*G = 0 := by rw [Matrix.sub_mul,hj,gG,sub_self]
  have h₂ : G*(J-G) = 0 := by rw [Matrix.mul_sub,hg,gG,sub_self]
  rw [patch,transpose_add,transpose_smul,transpose_sub,hG,hJ,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,gG,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h₁,h₂,
    nested_diff gG gJ hg hj,smul_zero,add_zero,zero_add,smul_smul,sq]

theorem project_le (hJ : Jᵀ = J) (gJ : J*J = J) (v : Coef Z d) :
    v ⬝ᵥ J *ᵥ v ≤ v ⬝ᵥ v := by
  have hp := Moment.test_nonneg (1-J) v
  rw [Moment.test_cov,transpose_sub,transpose_one,hJ,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,gJ,sub_self,sub_zero,sub_mulVec,
    one_mulVec,dotProduct_sub] at hp
  exact sub_nonneg.mp hp

theorem patch_short (ha : a^2 + b^2 = 1) (hu : b^2*u^2 ≤ 1)
    (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    Moment.Contractive (doubleInput G (patch G J u) a b) := by
  apply double_short _ _ (by linarith [sq_nonneg b])
  intro v
  have hp := Moment.test_nonneg (J-G) v
  rw [Moment.test_cov,transpose_sub,hG,hJ,nested_diff gG gJ hg (nested_rev hG hJ hg)] at hp
  rw [Moment.test_cov,Moment.test_cov,transpose_transpose,transpose_transpose,
    nested_patch hG gG hJ gJ hg,hG,gG,add_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  apply le_trans _ (project_le hJ gJ v)
  calc
    _ = (a^2+b^2)*(v ⬝ᵥ G *ᵥ v) + (b^2*u^2)*(v ⬝ᵥ (J-G) *ᵥ v) := by ring
    _ ≤ 1*(v ⬝ᵥ G *ᵥ v) + 1*(v ⬝ᵥ (J-G) *ᵥ v) := by
      rw [ha]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu hp)
    _ = _ := by rw [one_mul,one_mul,sub_mulVec,dotProduct_sub]; ring

end LogRank.Square.Fast.Arc

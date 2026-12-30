module

public import LogRank.ArcGate

/-! A smaller dial followed by the reciprocal larger dial retains exactly the smaller subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

omit [Fintype Z] in
theorem dial_sym (hg : Gᵀ=G) (hj : Jᵀ=J) (t : ℝ) :
    (dial G J t)ᵀ = dial G J t := by
  have hp : (patch G J t)ᵀ = patch G J t := by
    rw [patch,transpose_add,transpose_smul,transpose_sub,hg,hj]
  have hq : (t • kronecker J J)ᵀ = t • kronecker J J := by
    rw [transpose_smul,show (kronecker J J)ᵀ = kronecker Jᵀ Jᵀ from rfl,hj]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact congrFun (congrFun hp i) j
  · rfl
  · rfl
  · exact congrFun (congrFun hq i) j

theorem patch_cancel {t : ℝ} (hgg : G*G=G) (hgj : G*J=G)
    (hpg : P*G=G) (hpj : P*J=P) (ht : 0 < t) :
    patch G P t * patch G J t⁻¹ = P := by
  rw [patch,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,patch_keep hgg hgj,
    patch_left hpg hpj,patch,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  abel

theorem arms_ext {X Y : Matrix (Branch Z d) (Branch Z d) ℝ}
    (h : firstArm Z d * X = firstArm Z d * Y)
    (h' : nextArm Z d * X = nextArm Z d * Y) : X = Y := by
  apply mulVec_injective
  funext x i
  rcases i with i|i
  · have he := congrArg (fun A => A *ᵥ x) h
    simp only [← mulVec_mulVec,firstArm_apply] at he
    exact congrFun he i
  have he := congrArg (fun A => A *ᵥ x) h'
  simp only [← mulVec_mulVec,nextArm_apply] at he
  exact congrFun he i

theorem dial_cancel {t : ℝ} (hgg : G*G=G) (hgj : G*J=G)
    (hpg : P*G=G) (hpj : P*J=P) (ht : 0 < t) :
    dial G P t * dial G J t⁻¹ = joint P := by
  rw [show joint P = dial P P 1 by rw [joint,dial,patch_self,one_smul]]
  apply arms_ext
  · rw [← Matrix.mul_assoc,first_dial,Matrix.mul_assoc,first_dial,
      ← Matrix.mul_assoc,patch_cancel hgg hgj hpg hpj ht,first_dial,patch_self]
  rw [← Matrix.mul_assoc,next_dial,Matrix.mul_assoc,next_dial,← Matrix.mul_assoc,
    Matrix.smul_mul,Matrix.mul_smul,kron_comp,hpj,smul_smul,mul_inv_cancel₀ ht.ne',
    next_dial]

theorem joint_id (Z : Type) [Fintype Z] (d : ℕ) : joint (1 : Op Z d) = 1 := by
  rw [joint,Matrix.kronecker,one_kronecker_one]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply]

end GateProof

end LogRank.Square.Fast.Arc

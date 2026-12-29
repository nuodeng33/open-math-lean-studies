import MotionPencil

noncomputable section
namespace PeriodMotion
open Matrix Finset

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F]

theorem halfByHomotopy {P H : Matrix V V F} {c : F} (hc : c ≠ 0)
    (hs : P*P=0) (he : P*H+H*P=c • (1:Matrix V V F)) :
    P.rank + P.rank = Fintype.card V := by
  have hk : LinearMap.range P.mulVecLin = LinearMap.ker P.mulVecLin := by
    apply le_antisymm
    · rintro y ⟨x,rfl⟩
      change P *ᵥ (P *ᵥ x) = 0
      rw [mulVec_mulVec,hs,zero_mulVec]
    · intro y hy
      change P *ᵥ y = 0 at hy
      have h0 := congrArg (fun A : Matrix V V F => A *ᵥ y) he
      change (P*H+H*P) *ᵥ y = (c • (1:Matrix V V F)) *ᵥ y at h0
      rw [add_mulVec,←mulVec_mulVec,←mulVec_mulVec,hy,mulVec_zero,
        add_zero,smul_mulVec,one_mulVec] at h0
      refine ⟨c⁻¹ • H *ᵥ y,?_⟩
      change P *ᵥ (c⁻¹ • H *ᵥ y) = y
      rw [mulVec_smul,h0,inv_smul_smul₀ hc]
  have h := P.mulVecLin.finrank_range_add_finrank_ker
  rwa [←hk,finrank_range_mulVecLin,Module.finrank_pi] at h

theorem halfPencil {P H : Matrix V V F} {j : F} (hj : j*j = -1) [NeZero (2:F)]
    (hp : P*P = -1) (hu : H*H = -1) (hc : P*H = -(H*P)) :
    (P-j • H).rank + (P-j • H).rank = Fintype.card V := by
  refine halfByHomotopy (P:=P-j • H) (H:=P) (c:=-(2:F))
    (neg_ne_zero.mpr (two_ne_zero (α:=F))) ?_ ?_
  · rw [mul_sub,sub_mul,sub_mul,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
      mul_smul_comm,←SemigroupAction.mul_smul,hj,hp,hu,neg_one_smul,neg_neg,hc,smul_neg]
    abel
  · rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hp,hc,smul_neg,neg_smul,two_smul]
    abel

end PeriodMotion

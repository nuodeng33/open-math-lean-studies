import KSFullGramConvex

namespace KSGram
open KSClifford Finset KSEnergy
open scoped Matrix
noncomputable section

variable {N : Type*} [Fintype N]

def chargeMap (X : Mat ℝ N) : Tensor ℝ N →ₗ[ℝ] ℝ where
  toFun q := charge q X
  map_add' q r := by
    have e := jointCharge X q r 1 1
    simp only [one_mul] at e
    exact e
  map_smul' c q := linearCharge X q c

def gap (X A : Mat ℝ N) := chargeMap X - chargeMap A

theorem gapApply (X A : Mat ℝ N) (T : Tensor ℝ N) :
    gap X A T = charge T X - charge T A := rfl

variable [DecidableEq N] {X A B D K L J : Mat ℝ N}

theorem ownCharge (s : symplectic J) (k : Xᵀ = -X) (c : J*X=X*J) :
    charge (sq4 X) J = inner J X ^ 2 - 2 * inner X X := by
  have u : Adapted 1 (-J) J :=
    ⟨Matrix.transpose_one,by rw [neg_mul_neg,s.2],by rw [one_mul],
     by rw [Matrix.transpose_neg,s.1,neg_neg,mul_one]⟩
  have h : turn (-J) X = X := (congrArg (fun f : Op N => f X) (dropSign J)).trans
    (conByCommutator s c)
  rw [u.chargeSquare X k,h,scalar,one_mul,mul_one,inner,inner,s.1,neg_mul,Matrix.trace_neg,neg_sq]

omit [DecidableEq N] in
theorem pairCommutes {Y : Mat ℝ N} (k : K*Y=-(Y*K)) (l : L*Y=-(Y*L)) :
    L*K*Y=Y*(L*K) := by
  rw [Matrix.mul_assoc,k,mul_neg,←Matrix.mul_assoc,l,neg_mul,neg_neg,Matrix.mul_assoc]

theorem crossZero (k : symplectic J) (c : J*X=X*J) (s : J*B=-(B*J)) : inner X B = 0 := by
  have z := conSymmetric J k.1 X B
  rw [conByCommutator k c,conByAnti k s,inner,inner,mul_neg,Matrix.trace_neg] at z
  exact eq_zero_of_neg_eq z.symm

namespace Window
variable (w : Window A B D K L)
include w

theorem sympMix : symplectic (L*K) := productSymplectic w.l.skew w.k.skew w.anti

theorem onCommon (h : shared A B K L X) :
    gap (L*K) A (sq4 X) = inner (L*K) X ^ 2 := by
  obtain ⟨s,a,b,k,l⟩ := h
  have e := crossZero w.center.b b w.center.ba
  rw [gapApply,ownCharge w.sympMix s (pairCommutes k l),ownCharge w.center.a s a,
      innerComm A X,e]
  ring

theorem thirdZero (h : shared A B K L X) (m : symplectic J)
    (jk : J*K=-(K*J)) (jl : J*L=-(L*J)) (x : J*X=-(X*J)) :
    gap (L*K) A (sq4 X) = 0 := by
  rw [w.onCommon h,crossZero m (pairCommutes (opposite jk) (opposite jl)).symm x,zero_pow (by decide : 2 ≠ 0)]

end Window
end
end KSGram

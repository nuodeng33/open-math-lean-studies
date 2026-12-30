import KSFullGramSuffices

namespace KSGram
open KSFull KSClifford KSClifford.System
open scoped Matrix
noncomputable section

def liftNeg (u : V6) : VR := ![0,0,0,u 0,u 1,u 2,u 3,u 4,u 5]
def boost (u : V6) : VR := (5/4:ℝ) • cq + (3/4:ℝ) • liftNeg u

theorem zeros : tail6 cp = 0 ∧ tail6 cq = 0 ∧ tail6 ch = 0 := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem boostTail (u : V6) : tail6 (boost u) = (3/4:ℝ) • u := by
  funext i
  fin_cases i <;> simp [tail6,boost,liftNeg,cq]

theorem boostZero (u : V6) : boost u 0 = 0 := by simp [boost,liftNeg,cq]

theorem boostFrame {u : V6} (e : vdot u u = 1) : (fibre ℝ).orthonormal (boost u) cp := by
  refine ⟨?_,centerFrame.1.1,?_⟩
  · simp [dotF,boost,liftNeg,cq]
    simp [vdot,Fin.sum_univ_succ] at e
    linarith
  simp [dotF,boost,liftNeg,cq,cp]

theorem boostRotation (u : V6) :
    (fibre ℝ).rotation (boost u) cp = -((5/4:ℝ) • A) - (3/4:ℝ) • twist u := by
  rw [atCp,boostTail,twistScale]
  simp [boost,cq,liftNeg]

variable {U : Submodule ℝ V6} {X : M ℝ}

theorem fixed.a (h : fixed U X) : A*X=X*A := by
  have t := h.2 cp cq rfl rfl (zeros.1.symm ▸ U.zero_mem)
      (zeros.2.1.symm ▸ U.zero_mem) centerFrame.1
  rw [standardAxis,D₂,quat.a.1,mul_neg,←sub_eq_add_neg] at t
  exact sub_eq_zero.mp t

theorem fixed.test (h : fixed U X) {u : V6} (e : u ∈ U) (a : vdot u u = 1) :
    twist u * X = -(X * twist u) := by
  have b : tail6 (boost u) ∈ U := by rw [boostTail]; exact U.smul_mem _ e
  have t := h.2 (boost u) cp (boostZero _) rfl b (zeros.1.symm ▸ U.zero_mem) (boostFrame a)
  rw [boostRotation,D₂,Matrix.transpose_sub,Matrix.transpose_neg,Matrix.transpose_smul,
    Matrix.transpose_smul,quat.a.1,symTwist,smul_neg,neg_neg,sub_mul,mul_sub,neg_mul,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,h.a] at t
  apply eq_neg_of_add_eq_zero_right
  apply smul_right_injective _ (by norm_num : (3/4:ℝ) ≠ 0)
  dsimp only
  rw [smul_zero,smul_add]
  calc
    _ = -(-((5/4:ℝ) • (X*A)) - (3/4:ℝ) • (twist u*X) +
         ((5/4:ℝ) • (X*A) - (3/4:ℝ) • (X*twist u))) := by abel
    _ = 0 := by rw [t,neg_zero]

theorem over.restrict (h : over U X) : fixed U X :=
  ⟨h.1,fun x y _ _ => h.2 x y⟩

theorem over.b (h : over U X) : B*X=X*B := by
  have o : (fibre ℝ).orthonormal ch cp := by simp [orthonormal,dotF,ch,cp]
  have t := h.2 ch cp (zeros.2.2.symm ▸ U.zero_mem) (zeros.1.symm ▸ U.zero_mem) o
  have y : (fibre ℝ).rotation ch cp = B*A := by rw [atCp,zeros.2.2]; simp [ch,twist,negVec]
  rw [y,D₂,quat.productSkew,mul_neg,←sub_eq_add_neg,sub_eq_zero] at t
  have k := cmul t.symm h.restrict.a.symm
  rw [Matrix.mul_assoc B,quat.a.2,mul_neg,mul_one,mul_neg,neg_mul,neg_inj] at k
  exact k.symm

theorem over.test (h : over U X) {u : V6} (e : u ∈ U) (a : vdot u u = 1) :
    negVec u * X = -(X * negVec u) := by
  have k := congrArg (fun Y => Y * B) (h.restrict.test e a)
  simp only [twist,Matrix.mul_assoc,h.b,quat.b.2,mul_neg,mul_one,neg_mul,neg_neg] at k
  exact neg_eq_iff_eq_neg.mp k

end
end KSGram

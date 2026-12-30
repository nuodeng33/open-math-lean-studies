import KSFullCharge

namespace KSEnergy
open KSClifford Finset
noncomputable section

theorem conLinear {N : Type*} [Fintype N] (B : Mat ℝ N) (q r : Tensor ℝ N) (s t : ℝ) :
    con (fun i j k l => s*q i j k l + t*r i j k l) B = s • con q B + t • con r B := by
  ext i j
  simp only [con,Matrix.of_apply,add_mul,Matrix.add_apply,sum_add_distrib,Matrix.smul_apply,
    smul_eq_mul,mul_sum,mul_assoc]

end
end KSEnergy

namespace KSClifford.System
open KSEnergy
open scoped Matrix
noncomputable section
variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
variable (F : System ℝ I N)

def frame (x y a : I → ℝ) := F.orthonormal x y ∧
   F.dot a a = 1 ∧ F.dot x a = 0 ∧ F.dot y a = 0

def metric (x y a : I → ℝ) := F.invPlane a * F.rotation x y

theorem rotateSkew {x y a : I → ℝ} (h : F.frame x y a) :
    (F.rotation x y)ᵀ * F.invPlane a = -F.metric x y a := by
  have e := F.dPerpendicular h.1.2.2 a h.2.2.1 h.2.2.2
  have k := F.inversePlane a h.2.1
  have s := congrArg (fun r : Mat ℝ N => F.invPlane a * r * F.invPlane a) e
  rw [D₂,mul_add,add_mul,←Matrix.mul_assoc,←Matrix.mul_assoc (F.invPlane a) (F.plane a),
    k.2,one_mul,Matrix.mul_assoc _ (F.plane a),k.1,mul_one,mul_zero,zero_mul] at s
  exact eq_neg_of_add_eq_zero_right s

theorem matched {x y a : I → ℝ} (h : F.frame x y a) :
    Adapted (F.metric x y a) (F.rotation x y) (F.invPlane a) := by
  have c := F.complex x y h.1.1 h.1.2.1 h.1.2.2
  have w : F.metric x y a * F.rotation x y = -F.invPlane a := by
    rw [metric,Matrix.mul_assoc,c,mul_neg,mul_one]
  refine ⟨?_,c,w,?_⟩
  · unfold metric
    rw [Matrix.transpose_mul,F.invPlaneSkew,mul_neg,F.rotateSkew h,neg_neg,metric]
  · rw [metric,←Matrix.mul_assoc,F.rotateSkew h,neg_mul,w,neg_neg]

end
end KSClifford.System

namespace KSFull
open KSClifford KSEnergy
noncomputable section

theorem flux (a : VR) :
    con (zL ℝ) ((fibre ℝ).invPlane a) = (256000:ℝ) • (fibre ℝ).plane a := by
  rw [overField,conLinear, (fibre ℝ).conNormal,(fibre ℝ).conNormalChi,smul_neg,smul_smul,
    smul_smul,←neg_smul,←add_smul]
  norm_num [Axis,C]

theorem chargeExact (a : VR) (h : (fibre ℝ).dot a a = 1) :
    charge (zL ℝ) ((fibre ℝ).invPlane a) = -8192000 := by
  rw [charge,flux,mul_smul_comm,((fibre ℝ).inversePlane a h).2,Matrix.trace_smul,
    Matrix.trace_one,smul_eq_mul]
  norm_num [C]

theorem centerMetric : (fibre ℝ).metric cp cq ch = 1 := by
  have p : (fibre ℝ).plane ch = (fibre ℝ).rotation cp cq := by
    rw [centerRotation,KSClifford.System.plane_apply]
    simp [ch,Fin.sum_univ_succ,fibreP,actualP]
    rfl
  rw [KSClifford.System.metric,←p,((fibre ℝ).inversePlane ch centerFrame.2.1).2]

end
end KSFull

import KSFullGramLimit

namespace KSGram
open KSFull KSClifford KSClifford.System Finset
open scoped Matrix
noncomputable section

def tail6 (x : VR) : V6 := ![x 3,x 4,x 5,x 6,x 7,x 8]

def over (U : Submodule ℝ V6) (X : M ℝ) : Prop :=
  Xᵀ = -X ∧ ∀ x y : VR, tail6 x ∈ U → tail6 y ∈ U →
     (fibre ℝ).orthonormal x y → D₂ ((fibre ℝ).rotation x y) X = 0

def fixed (U : Submodule ℝ V6) (X : M ℝ) : Prop :=
  Xᵀ = -X ∧ ∀ x y : VR, x 0 = 0 → y 0 = 0 → tail6 x ∈ U → tail6 y ∈ U →
     (fibre ℝ).orthonormal x y → D₂ ((fibre ℝ).rotation x y) X = 0

def twist (u : V6) := negVec u * B

def baseTests (U : Submodule ℝ V6) (X : M ℝ) :=
  Xᵀ = -X ∧ A*X=X*A ∧ ∀ u ∈ U, twist u * X = -(X * twist u)

theorem symTwist (u : V6) : (twist u)ᵀ = twist u :=
  symmetricProduct (vecCommutes u).1 quat.b.1 (vecCommutes u).2.2.1

theorem twistD (u : V6) : twist u * D = -(D * twist u) := by
  rw [twist,Matrix.mul_assoc,←quat.db,←Matrix.mul_assoc,(vecCommutes u).2.2.2,
    neg_mul,Matrix.mul_assoc]

theorem planeAll (x : VR) : (fibre ℝ).plane x =
    x 0 • A + x 1 • B + x 2 • (B*A) + negVec (tail6 x) := by
  rw [thirdAxis]
  simp [plane_apply,A,B,negVec,S,rest,tail6,Fin.sum_univ_succ]
  abel

theorem vecByPlane (x : VR) : (fibre ℝ).vec x = -((fibre ℝ).plane x * D) := by
  rw [plane,show (fibre ℝ).χ=D from rfl,Matrix.mul_assoc,quat.d.2,mul_neg,mul_one,neg_neg]

theorem atCp (x : VR) : (fibre ℝ).rotation x cp =
   x 0 • (B*A) + x 1 • (1:M ℝ) - x 2 • A - twist (tail6 x) := by
  have p : (fibre ℝ).plane cp = B := by simp [plane_apply,B,cp,Fin.sum_univ_succ]
  have h : (fibre ℝ).rotation x cp = -((fibre ℝ).plane x * B) := by
    rw [rotation,vecByPlane,vecByPlane,p,neg_mul_neg,Matrix.mul_assoc,←Matrix.mul_assoc D,
      quat.db,Matrix.mul_assoc B,quat.d.2,mul_neg,mul_one,mul_neg]
  have ab := opposite quat.ba
  have m : B*A*B = A := by
    rw [Matrix.mul_assoc,ab,mul_neg,←Matrix.mul_assoc,quat.b.2,neg_mul,one_mul,neg_neg]
  rw [h,planeAll,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    ab,quat.b.2,m,twist]
  module

theorem turnByCp (x y : VR) : (fibre ℝ).rotation x y =
    (fibre ℝ).rotation x cp *
      ((2 * (fibre ℝ).dot y cp) • (1:M ℝ) - (fibre ℝ).rotation y cp) := by
  have e : (2 * (fibre ℝ).dot y cp) • (1:M ℝ) - (fibre ℝ).rotation y cp =
      (fibre ℝ).rotation cp y := by
    rw [←clifford,rotation,rotation,add_sub_cancel_left]
  rw [e,rotation,rotation,rotation,Matrix.mul_assoc,←Matrix.mul_assoc ((fibre ℝ).vec cp),
    vecSquare,centerFrame.1.1,one_smul,one_mul]

theorem byCommuting {X g : M ℝ} (h : D₂ g D = 0) (e : g*(X*D)=X*D*g) :
    D₂ g X = 0 := by
  have a := (fibre ℝ).dPlane h (X*D)
  rw [show (fibre ℝ).χ=D from rfl,e,sub_self,zero_mul,Matrix.mul_assoc,quat.d.2,mul_neg,
       mul_one,D₂,mul_neg,neg_mul,←neg_add] at a
  exact neg_eq_zero.mp a

end
end KSGram

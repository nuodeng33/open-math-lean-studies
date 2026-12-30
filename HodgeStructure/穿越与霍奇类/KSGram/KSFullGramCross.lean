import KSFullGramNull

namespace KSGram
open KSFull
open scoped Matrix
noncomputable section
variable {u w : V6} {g h X : M ℝ}

theorem bridgeInvolution (p : vdot w w=1) : bridge w * bridge w = 1 := by
  rw [bridge,neg_mul_neg,Matrix.mul_assoc,←Matrix.mul_assoc A,←(vecNegative p).a,
    Matrix.mul_assoc (negVec w) A,quat.a.2,mul_neg,mul_one,mul_neg,(vecNegative p).skew.2,neg_neg]

theorem bridgeA (w : V6) : A*bridge w=bridge w*A := by
  rw [bridge,mul_neg,neg_mul,←Matrix.mul_assoc,(vecCommutes w).2.1]

theorem interchange {x y z q : M ℝ} (h : y*z=z*y) :
    (x*y)*(z*q)=x*z*(y*q) := by
  rw [Matrix.mul_assoc,←Matrix.mul_assoc y,h]
  simp only [Matrix.mul_assoc]

theorem bridgeTwist (p : vdot u w=0) : twist u * bridge w = bridge w * twist u := by
  rw [twist,bridge,mul_neg,neg_mul,interchange (vecCommutes w).2.2.1.symm,
    interchange (vecCommutes u).2.1.symm,vecAnti p,quat.ba,neg_mul,mul_neg]

theorem bridgeTwistSelf (p : vdot w w=1) :
    twist w * bridge w = -(bridge w * twist w) := by
  rw [twist,bridge,mul_neg,neg_mul,neg_neg,interchange (vecNegative p).b.symm,
    interchange (vecNegative p).a.symm,quat.ba,mul_neg,neg_neg]

theorem bridgedTwist (p : vdot w w=1) : bridge w * twist w = A*B := by
  rw [bridge,twist,neg_mul,interchange (vecNegative p).a.symm,(vecNegative p).skew.2,
    neg_mul,one_mul,neg_neg]

theorem realSkew (s : gᵀ = g) (x : Xᵀ = -X) : (realX g X)ᵀ = -realX g X := by
  rw [realX,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,
    s,x,neg_mul,mul_neg,Matrix.mul_assoc,neg_sub_neg,←smul_neg,neg_sub]

theorem imagSkew (s : gᵀ = g) (x : Xᵀ = -X) : (imagX g X)ᵀ = -imagX g X := by
  rw [imagX,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,
    s,x,mul_neg,neg_mul,add_comm,←neg_add,smul_neg]

theorem commShift (c : h*g=g*h) (j : h*X=X*h) :
    h*realX g X=realX g X*h ∧ h*imagX g X=imagX g X*h := by
  have p := cmul c j
  simp only [realX,imagX,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_add,add_mul,
    cmul p c,p,cmul j c,j,and_self]

theorem antiShift (c : h*g=g*h) (j : h*X=-(X*h)) :
    h*realX g X=-(realX g X*h) ∧ h*imagX g X=-(imagX g X*h) := by
  have p : h*(g*X)=-(g*X*h) := by rw [←Matrix.mul_assoc,c,Matrix.mul_assoc,j,mul_neg,Matrix.mul_assoc]
  have q (Y : M ℝ) (e : h*Y=-(Y*h)) : h*(Y*g)=-(Y*g*h) := by
    rw [←Matrix.mul_assoc,e,neg_mul,Matrix.mul_assoc,c,Matrix.mul_assoc]
  simp only [realX,imagX,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_add,add_mul,
    q _ p,p,q _ j,j,←smul_neg,neg_sub,neg_sub_neg,neg_add,and_self]

end
end KSGram

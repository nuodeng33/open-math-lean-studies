import KSFullGramShiftTotal

namespace KSGram
open KSFull
open scoped Matrix
noncomputable section

variable {g h X : M ℝ}

theorem oppositeShift (sq : g*g=1) (c : h*g=-(g*h)) (j : h*X=-(X*h)) :
    g*h*realX g X=realX g X*(g*h) ∧ g*h*imagX g X=imagX g X*(g*h) := by
  have a : g*h*X=-(g*X*h) := by rw [Matrix.mul_assoc,j,mul_neg,Matrix.mul_assoc]
  have b : g*h*(g*X)=X*h := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc g h,c,mul_neg,←Matrix.mul_assoc,sq,one_mul,
       neg_mul,j,neg_neg]
  have d : g*h*(X*g)=g*X*g*h := by
    rw [←Matrix.mul_assoc,a,neg_mul,Matrix.mul_assoc (g*X),c,mul_neg,neg_neg,Matrix.mul_assoc (g*X)]
  have r : g*h*(g*X*g)=-(X*(g*h)) := by rw [←Matrix.mul_assoc,b,Matrix.mul_assoc,c,mul_neg]
  have e : g*X*g*(g*h) = g*X*h := by rw [←Matrix.mul_assoc,Matrix.mul_assoc (g*X),sq,mul_one]
  constructor
  · rw [realX,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,a,r,e,neg_sub_neg]
  rw [imagX,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,b,d,
    ←Matrix.mul_assoc (X*g),←Matrix.mul_assoc (g*X),Matrix.mul_assoc X g g,sq,mul_one,add_comm]

theorem dropB (a : A*X=X*A) (j : A*B*X=X*(A*B)) : B*X=X*B := by
  have p := cmul a.symm j.symm
  rw [←Matrix.mul_assoc A,quat.a.2,neg_mul,one_mul,mul_neg,neg_mul,neg_inj] at p
  exact p.symm

theorem axisFromTwist {u : V6} (b : B*X=X*B) (h : twist u*X=-(X*twist u)) :
    negVec u * X = -(X * negVec u) := by
  have k := congrArg (fun Y => Y * B) h
  simp only [twist,Matrix.mul_assoc,b,quat.b.2,mul_neg,mul_one,neg_mul,neg_neg] at k
  exact neg_eq_iff_eq_neg.mp k

theorem fixed.returnBoth {U : Submodule ℝ V6} {u v w : V6} (t : Triple u v w)
    (a : u ∈ U) (b : v ∈ U) (c : w ∈ U) (h : fixed U X) :
    shared A B (negVec u) (negVec v) (realX (bridge w) X) ∧
    shared A B (negVec u) (negVec v) (imagX (bridge w) X) := by
  have p := commShift (bridgeA w) h.a
  have q := antiShift (bridgeTwist t.uw) (h.test a t.first)
  have y := antiShift (bridgeTwist t.vw) (h.test b t.second)
  have d := oppositeShift (bridgeInvolution t.three) (bridgeTwistSelf t.three) (h.test c t.three)
  rw [bridgedTwist t.three] at d
  have u₁ := dropB p.1 d.1
  have u₂ := dropB p.2 d.2
  exact ⟨⟨realSkew (bridgeSymmetric _) h.1,p.1,u₁,axisFromTwist u₁ q.1,
    axisFromTwist u₁ y.1⟩,⟨imagSkew (bridgeSymmetric _) h.1,p.2,u₂,
    axisFromTwist u₂ q.2,axisFromTwist u₂ y.2⟩⟩

end
end KSGram

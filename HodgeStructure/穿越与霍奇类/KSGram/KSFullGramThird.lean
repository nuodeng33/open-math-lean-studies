import KSFullGramCross

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section
variable {g h X : M ℝ}

theorem specialShift (sq : g*g=1) (c : h*g=-(g*h)) (j : g*h*X=X*(g*h)) :
    h*realX g X=-(realX g X*h) ∧ h*imagX g X=-(imagX g X*h) := by
  have a : h*X=g*X*g*h := by
    calc
      _ = g*(g*h*X) := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,sq,one_mul]
      _ = _ := by rw [j,←Matrix.mul_assoc,←Matrix.mul_assoc]
  have b : h*(g*X)=-(X*g*h) := by rw [←Matrix.mul_assoc,c,neg_mul,j,Matrix.mul_assoc X]
  have d : h*(X*g)=-(g*X*h) := by
    rw [←Matrix.mul_assoc,a,Matrix.mul_assoc (g*X*g),c,mul_neg,←Matrix.mul_assoc,
      Matrix.mul_assoc (g*X) g,sq,mul_one]
  have f : h*(g*X*g)=X*h := by
    rw [←Matrix.mul_assoc,b,neg_mul,Matrix.mul_assoc (X*g),c,mul_neg,neg_neg,←Matrix.mul_assoc,
      Matrix.mul_assoc X g,sq,mul_one]
  constructor
  · rw [realX,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,a,f,←smul_neg,neg_sub]
  rw [imagX,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,b,d,add_comm,←neg_add,smul_neg]

theorem Triple.both {u v w : V6} (t : Triple u v w) (r : shared A B (negVec u) (negVec v) X) :
    fixed (triSpace u v w) (realX (bridge w) X) ∧ fixed (triSpace u v w) (imagX (bridge w) X) := by
  obtain ⟨s,a,b,k,l⟩ := r
  have p := commShift (bridgeA w) a
  have q := antiShift (bridgeTwist t.uw) (twistAnti b k)
  have y := antiShift (bridgeTwist t.vw) (twistAnti b l)
  have f : bridge w * twist w * X = X * (bridge w * twist w) := by
    rw [bridgedTwist t.three]
    exact (cmul a.symm b.symm).symm
  have d := specialShift (bridgeInvolution t.three) (bridgeTwistSelf t.three) f
  constructor
  · apply baseTests.exact
    refine fromGenerators (realSkew (bridgeSymmetric _) s) p.1 ?_
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro j (rfl|rfl|rfl)
    · exact q.1
    · exact y.1
    exact d.1
  apply baseTests.exact
  refine fromGenerators (imagSkew (bridgeSymmetric _) s) p.2 ?_
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro j (rfl|rfl|rfl)
  · exact q.2
  · exact y.2
  exact d.2

end
end KSGram

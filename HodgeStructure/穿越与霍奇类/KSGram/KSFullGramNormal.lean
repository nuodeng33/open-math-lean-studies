import KSFullGramOne

namespace KSGram
open KSFull KSClifford KSClifford.System KSEnergy
open scoped Matrix
noncomputable section

theorem inverseFormula (n : VR) : (fibre ℝ).invPlane n =
    n 0 • (-A) + n 1 • (-B) + n 2 • (-(B*A)) + negVec (tail6 n) := by
  have d : (fibre ℝ).dual = -D := by
    have k : D*(fibre ℝ).dual = 1 := (fibre ℝ).inverse
    calc
      _ = -(D*D)*(fibre ℝ).dual := by rw [quat.d.2,neg_neg,one_mul]
      _ = _ := by rw [neg_mul,Matrix.mul_assoc,k,mul_one]
  have c (Y : M ℝ) (h : D * Y = Y * D) : D * Y * D = -Y := by
    rw [h,Matrix.mul_assoc,quat.d.2,mul_neg,mul_one]
  have f (x : V6) : D * negVec x * D = negVec x := by
    rw [opposite (vecCommutes x).2.2.2,neg_mul,Matrix.mul_assoc,quat.d.2,mul_neg,mul_one,neg_neg]
  rw [invPlane,d,vecByPlane,neg_mul_neg,←Matrix.mul_assoc,planeAll]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,c _ quat.da,c _ quat.db,
    c _ (cmul quat.db quat.da),f]

theorem tracePair {X J Y : M ℝ} (a : symplectic J) (b : Yᵀ = -Y)
    (c : J*X=X*J) (e : J*Y=-(Y*J)) : (Y*X).trace=0 := by
  have h := crossZero a c e
  rw [innerComm,inner,b,neg_mul,Matrix.trace_neg,neg_eq_zero] at h
  exact h

theorem noTrace {X Y : M ℝ} (h : X*Y=-(Y*X)) : (X*Y).trace = 0 := by
  have k := congrArg Matrix.trace h
  rw [Matrix.trace_neg,Matrix.trace_mul_comm Y] at k
  exact eq_zero_of_neg_eq k.symm

theorem sharedTrace {X : M ℝ} {u v : V6} (h : shared A B (negVec u) (negVec v) X)
    (n : VR) (q : tail6 n ∈ pairSpace u v) : ((fibre ℝ).invPlane n * X).trace = 0 := by
  obtain ⟨s,a,b,k,l⟩ := h
  have g : baseTests (pairSpace u v) X := by
    refine fromGenerators s a ?_
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro i (rfl|rfl)
    · exact twistAnti b k
    exact twistAnti b l
  have z := noTrace (axisFromTwist b (g.2.2 _ q))
  have p := tracePair quat.b quat.a.1 b quat.ba
  have r := tracePair quat.a quat.b.1 a (opposite quat.ba)
  have t : A*(B*A)=-(B*A*A) := by rw [←Matrix.mul_assoc,opposite quat.ba,neg_mul]
  have j := tracePair quat.a quat.productSkew a t
  simp only [inverseFormula,add_mul,smul_mul_assoc,neg_mul,Matrix.trace_add,Matrix.trace_smul,
     Matrix.trace_neg,z,p,r,j,neg_zero,smul_zero,add_zero]

theorem sharedPrimitive {X : M ℝ} {u v : V6} (h : shared A B (negVec u) (negVec v) X)
    {x y n : VR} (p : tail6 x ∈ pairSpace u v) (q : tail6 y ∈ pairSpace u v)
    (r : tail6 n ∈ pairSpace u v) (t : (fibre ℝ).frame x y n) :
    primitive ((fibre ℝ).rotation x y) ((fibre ℝ).invPlane n) X :=
  ⟨(invariantIff ((fibre ℝ).complex x y t.1.1 t.1.2.1 t.1.2.2)).mp
    ((overPair h).2 _ _ p q t.1),sharedTrace h n r⟩

end
end KSGram

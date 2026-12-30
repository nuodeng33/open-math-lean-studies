import KSFullGramPeriod

namespace KSGram
open KSFull KSClifford KSClifford.System Finset
open scoped Matrix
noncomputable section
variable {U : Submodule ℝ V6} {X : M ℝ}

theorem baseTests.withCp (h : baseTests U X) {x : VR} (t : tail6 x ∈ U)
    (extra : x 0=0 ∨ B*X=X*B) :
    (fibre ℝ).rotation x cp * (X*D) = X*D * (fibre ℝ).rotation x cp := by
  have v := cmul h.2.1 quat.da.symm
  have e : (x 0 • (B*A)) * (X*D) = X*D * (x 0 • (B*A)) := by
    rcases extra with z|b
    · simp [z]
    rw [smul_mul_assoc,mul_smul_comm]
    exact congrArg (fun Y : M ℝ => x 0 • Y) (cmul (cmul b quat.db.symm).symm v.symm).symm
  have j := pairCommutes (opposite (twistD (tail6 x))) (opposite (h.2.2 _ t))
  rw [atCp,sub_mul,sub_mul,add_mul,mul_sub,mul_sub,mul_add,e,j]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,v]

theorem baseTests.period (h : baseTests U X) {x y : VR}
    (tx : tail6 x ∈ U) (ty : tail6 y ∈ U)
    (ex : x 0=0 ∨ B*X=X*B) (ey : y 0=0 ∨ B*X=X*B) (o : (fibre ℝ).orthonormal x y) :
    D₂ ((fibre ℝ).rotation x y) X = 0 := by
  apply byCommuting ((fibre ℝ).dChi o.2.2)
  rw [turnByCp]
  apply Eq.symm
  apply cmul (h.withCp tx ex).symm
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,h.withCp ty ey]

theorem baseTests.exact (h : baseTests U X) : fixed U X :=
  ⟨h.1,fun _ _ a b i j => h.period i j (.inl a) (.inl b)⟩

theorem baseTests.all (h : baseTests U X) (b : B*X=X*B) : over U X :=
  ⟨h.1,fun _ _ i j => h.period i j (.inr b) (.inr b)⟩

theorem twistScale (u : V6) (a : ℝ) : twist (a • u) = a • twist u := by
  simp only [twist,negVec,Pi.smul_apply,smul_eq_mul,mul_smul,←smul_sum,smul_mul_assoc]

theorem twistAdd (u v : V6) : twist (u+v) = twist u + twist v := by
  simp only [twist,negVec,Pi.add_apply,add_smul,sum_add_distrib,add_mul]

theorem fromGenerators {s : Set V6} (sk : Xᵀ = -X) (a : A*X=X*A)
    (t : ∀ u ∈ s, twist u * X = -(X*twist u)) : baseTests (Submodule.span ℝ s) X := by
  refine ⟨sk,a,?_⟩
  intro u h
  induction h using Submodule.span_induction with
  | mem y j => exact t y j
  | zero => simp [twist,negVec]
  | add y z _ _ e f => rw [twistAdd,add_mul,mul_add,e,f,neg_add]
  | smul r y _ e => rw [twistScale,smul_mul_assoc,mul_smul_comm,e,smul_neg]

theorem twistAnti {v : V6} (b : B*X=X*B) (h : negVec v*X = -(X*negVec v)) :
    twist v*X=-(X*twist v) := by
  rw [twist,Matrix.mul_assoc,b,←Matrix.mul_assoc,h,neg_mul,Matrix.mul_assoc]

theorem overPair {u v : V6} (h : shared A B (negVec u) (negVec v) X) :
    over (Submodule.span ℝ {u,v}) X := by
  obtain ⟨z,a,b,k,l⟩ := h
  refine (fromGenerators z a ?_).all b
  rintro _ (rfl|t)
  · exact twistAnti b k
  obtain rfl := Set.mem_singleton_iff.mp t
  exact twistAnti b l

end
end KSGram

import KSFullSandwich

namespace KSClifford.System
open KSEnergy
open scoped Matrix
noncomputable section
variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
variable (F : System ℝ I N) {x y a n : I → ℝ}

def tangent (x y a : I → ℝ) := F.plane a * (F.rotation x y)ᵀ

omit [DecidableEq I] in
theorem planeSkew (v : I → ℝ) : (F.plane v)ᵀ = -F.plane v := by
  rw [plane,Matrix.transpose_mul,F.skew,neg_mul,F.liftCompat]

theorem tangentSymm (h : F.dot x y = 0) (hx : F.dot x n = 0) (hy : F.dot y n = 0) :
    (F.tangent x y n)ᵀ = F.tangent x y n := by
  have e := F.dPerpendicular h n hx hy
  rw [D₂] at e
  rw [tangent,Matrix.transpose_mul,Matrix.transpose_transpose,F.planeSkew,mul_neg,
    eq_neg_of_add_eq_zero_left e,neg_neg]

theorem tangentInverse (h : F.frame x y a) :
    F.metric x y a * F.tangent x y a = 1 := by
  have b := (F.matched h).complex
  have m := F.dPerpendicular h.1.2.2 a h.2.2.1 h.2.2.2
  rw [D₂] at m
  rw [tangent,eq_neg_of_add_eq_zero_right m,metric,mul_neg,Matrix.mul_assoc,
    ←Matrix.mul_assoc (F.rotation x y),b,neg_mul,one_mul,mul_neg,
    (F.inversePlane _ h.2.1).2,neg_neg]

theorem tangentGood (f : F.frame x y a) (v : F.valid x y a) : metricPositive (F.tangent x y a) :=
  inversePositive v.2 (F.tangentSymm f.1.2.2 f.2.2.1 f.2.2.2) (F.tangentInverse f)

theorem sendTangent (x y n : I → ℝ) (h : F.dot a a = 1) :
    (F.vec n * F.vec a) * F.tangent x y a = F.tangent x y n := by
  rw [tangent,tangent,plane,plane,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.mul_assoc (F.vec n) (F.vec a),F.vecSquare,h,one_smul,mul_one]

theorem nextTangent (x y a n : I → ℝ) :
    (F.vec n * F.vec a) * F.tangent x y n + F.dot n n • F.tangent x y a =
      (2*F.dot a n) • F.tangent x y n := by
  have e : F.vec n * F.vec a * F.vec n + F.dot n n • F.vec a =
      (2*F.dot a n) • F.vec n := by
    have p := congrArg (fun t => F.vec n * t) (F.clifford a n)
    rw [mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,F.vecSquare,
      smul_mul_assoc,one_mul,mul_smul_comm,mul_one] at p
    exact p
  simp only [tangent,plane,←Matrix.mul_assoc]
  rw [←smul_mul_assoc,←smul_mul_assoc,←add_mul,←add_mul,e,smul_mul_assoc,smul_mul_assoc]

theorem sandwich (f : F.frame x y a) (hx : F.dot x n = 0) (hy : F.dot y n = 0) :
    let T := (F.vec n * F.vec a)ᵀ
    (2*F.dot a n) • F.tangent x y n =
      Tᵀ * F.tangent x y a * T + F.dot n n • F.tangent x y a := by
  have e := congrArg Matrix.transpose (F.sendTangent x y n f.2.1)
  rw [Matrix.transpose_mul,F.tangentSymm f.1.2.2 f.2.2.1 f.2.2.2,F.tangentSymm f.1.2.2 hx hy] at e
  dsimp only
  rw [Matrix.transpose_transpose,Matrix.mul_assoc,e,F.nextTangent]

theorem eitherSign (f : F.frame x y a) (v : F.valid x y a)
    (hx : F.dot x n = 0) (hy : F.dot y n = 0) (hn : 0 < F.dot n n) :
    Polar (F.rotation x y) (F.plane n) ∨ Polar (F.rotation x y) (-F.plane n) := by
  have e := F.dPerpendicular f.1.2.2 n hx hy
  have g := F.tangentSymm f.1.2.2 hx hy
  obtain b|b := signedPositive (F.tangentGood f v) hn (F.sandwich f hx hy)
  · exact Or.inl ⟨F.planeSkew _,e,metricPosDef b g⟩
  right
  refine ⟨by rw [Matrix.transpose_neg,F.planeSkew],?_,?_⟩
  · rw [D₂] at e
    rw [mul_neg,neg_mul,←neg_add,e,neg_zero]
  rw [neg_mul]
  exact metricPosDef (G:=-F.tangent x y n) b (by rw [Matrix.transpose_neg,g])

end
end KSClifford.System

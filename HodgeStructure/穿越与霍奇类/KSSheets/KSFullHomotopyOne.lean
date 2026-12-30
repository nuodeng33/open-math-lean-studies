import KSFullPushAll

namespace KSHomotopy
open KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Exterior multiplication on a shifted length-two resolution. -/
def lower (a b : R) : Box M →ₗ[R] Box M where
  toFun x := ![b • x 1 - a • x 2,-(a • x 3),-(b • x 3),0]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [smul_add] <;> abel
  map_smul' := by
    intro r x
    funext i
    fin_cases i <;> simp [smul_sub,smul_comm a r,smul_comm b r]

theorem lowerSquared (a b : R) (x : Box M) :
    lower a b (lower a b x) = 0 := by
  funext i
  fin_cases i <;> simp [lower,smul_comm a b]

theorem contraction (f : R × R) (a b : R) (x : Box M) :
    D f (lower a b x) + lower a b (D f x) = (f.1*a+f.2*b) • x := by
  funext i
  fin_cases i <;> simp [lower,D,add_smul,mul_smul,smul_sub,smul_comm a f.1,
    smul_comm a f.2,smul_comm b f.1,smul_comm b f.2] <;> abel

theorem oneStep (f : R × R) (e a b : R) (h : f.1*a+f.2*b = 1-e) (x : Box M) :
    D f (lower a b x) + lower a b (D f x) = x - e • x := by
  rw [contraction,h,sub_smul,one_smul]

theorem grade (a b : R) (n : ℕ) (x : Box M)
    (p : ∀ i, wt i ≠ n → x i = 0) (j : Fin 4) (h : wt j + 1 ≠ n) :
    lower a b x j = 0 := by
  fin_cases j
  · change b • x 1 - a • x 2 = 0
    rw [p 1 h,p 2 h,smul_zero,smul_zero,sub_zero]
  · change -(a • x 3) = 0
    rw [p 3 h,smul_zero,neg_zero]
  · change -(b • x 3) = 0
    rw [p 3 h,smul_zero,neg_zero]
  rfl

end
end KSHomotopy
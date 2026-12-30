import KSFullHomotopyOuter

namespace KSHomotopy
open KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def two (a b c d : R) : Both M →ₗ[R] Both M := -lower (M:=Box M) a b + inner (M:=M) c d

theorem combined (a b c d : R) (f g : R × R) (x : Both M) :
    product f g (two a b c d x) + two a b c d (product f g x) =
      (f.1*a+f.2*b+(g.1*c+g.2*d)) • x := by
  simp only [two,LinearMap.add_apply,LinearMap.neg_apply,productAdd]
  rw [add_add_add_comm,←sub_eq_add_neg,outer,second,←add_smul]

theorem twoStep (f g : R × R) (e a b c d : R)
    (h : f.1*a+f.2*b+(g.1*c+g.2*d) = 1-e) (x : Both M) :
    product f g (two a b c d x) + two a b c d (product f g x) = x - e • x := by
  rw [combined,h,sub_smul,one_smul]

theorem outerGrade (a b : R) (n : ℕ) (x : Both M)
    (p : Pure n x) (i j : Fin 4) (h : wt i + wt j + 1 ≠ n) :
    lower a b x i j = 0 := by
  fin_cases i
  · change b • x 1 j - a • x 2 j = 0
    rw [p.vanish (show wt 1 + wt j ≠ n by simp [wt] at h ⊢; omega),
      p.vanish (show wt 2 + wt j ≠ n by simp [wt] at h ⊢; omega),smul_zero,smul_zero,sub_zero]
  · change -(a • x 3 j) = 0
    rw [p.vanish (show wt 3 + wt j ≠ n by simp [wt] at h ⊢; omega),smul_zero,neg_zero]
  · change -(b • x 3 j) = 0
    rw [p.vanish (show wt 3 + wt j ≠ n by simp [wt] at h ⊢; omega),smul_zero,neg_zero]
  rfl

theorem switchGrade (n : ℕ) (x : Both M) (p : Pure n x) :
    Pure n (transpose R x) := by
  funext i j
  rw [part]
  split
  · rfl
  rename_i h
  change 0 = KSUnary.twist i j (x j i)
  rw [p.vanish (show wt j + wt i ≠ n by rwa [add_comm])]
  simp [KSUnary.twist]

theorem gradeTwo (a b c d : R) (n : ℕ) (x : Both M)
    (p : Pure n x) (i j : Fin 4) (h : wt i + wt j + 1 ≠ n) :
    two a b c d x i j = 0 := by
  change -(lower a b x i j) + KSUnary.twist i j (-(lower c d (transpose R x) j i)) = 0
  rw [outerGrade a b n x p i j h,outerGrade c d n _ (switchGrade (R:=R) n x p) j i
    (by rwa [add_comm (wt j)])]
  simp [KSUnary.twist]

end
end KSHomotopy